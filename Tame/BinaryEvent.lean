module
public import Tame.StageEvent
public import Tame.TrimStep

@[expose] public section

/-! The two disjoint sets of embeddings and the matching gates on their supports. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR
namespace Tame.Table
open Packet Aux
noncomputable section
variable {t : Table} {i j : t.I} {f : Mask t.H} (hf : t.Binary i j f) (sp : Spectator)
  {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {p : Reg (s.P N l)} {y : Reg (Positions l)} (hp : Disjoint p.bits y.bits)
  (a : Fin N) (b : Bool)

def select (i j : t.I) (f : Mask t.H) (b : Bool) : Set (FinEmb t.L t.p) :=
  {v | t.bit i j f (t.embEquiv.symm v) = if b then 1 else 0}

theorem select_card (i j : t.I) (f : Mask t.H) :
    (select i j f b).ncard = {v | t.bit i j f v = if b then 1 else 0}.ncard := by
  have he : select i j f b =
      t.embEquiv '' {v | t.bit i j f v = if b then 1 else 0} := by
    ext v
    constructor
    · exact fun hv => ⟨t.embEquiv.symm v,hv,t.embEquiv.apply_symm_apply v⟩
    · rintro ⟨x,hx,rfl⟩
      simp only [select,Set.mem_ofPred_eq,Equiv.symm_apply_apply]
      exact hx
  rw [he,Set.ncard_image_of_injective _ t.embEquiv.injective]

open scoped Classical in
def binaryEvent (hf : t.Binary i j f) : StageEvent (t.script sp) t.p where
  ev := (select i j f b).toFinset
  gate v := move hp i j f a (t.embEquiv.symm v)
  mass := by
    change (Module.finrank ℚ t.L : ℝ) ≤ 3 * ((select i j f b).toFinset.card : ℝ)
    rw [← Set.ncard_eq_toFinset_card' (select i j f b),select_card]
    rw [← IsGalois.card_aut_eq_finrank]
    exact_mod_cast hf.2 (if b then 1 else 0)

theorem event_mem (v : FinEmb t.L t.p) :
    v ∈ (binaryEvent sp hp a b hf).ev ↔
    t.bit i j f (t.embEquiv.symm v) = if b then 1 else 0 := by
  classical
  exact Set.mem_toFinset (s := select i j f b)

variable [TapeTheory] [OpsTheory] (M : Model (t.script sp)) (h : ℝ)

theorem event_image {v} (hv : v ∈ (binaryEvent sp hp a b hf).ev) :
    M.meter.act ((binaryEvent sp hp a b hf).gate v)
      (Packet.branch (t.site sp M) (p := p) (y := y) i j f a h b) =
        Packet.branch (t.site sp M) (p := p) (y := y) i j f a h false := by
  rw [Packet.branch_false]
  exact step_image (u := t.site sp M) hp i j f a _ h hf.1
    ((event_mem hf sp hp a b v).mp hv)

end
end Tame.Table
