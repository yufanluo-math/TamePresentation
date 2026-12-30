module
public import Tame.CheapFamily
public import OAI.NumberTheory.ShaFiniteness.Activation.Duty
public import OAI.NumberTheory.ShaFiniteness.Activation.Show
public import OAI.NumberTheory.ShaFiniteness.Assembly.Event

@[expose] public section

/-! Monotonicity of degree on the test lattice at the critical width.
Each such cut comes from a neutral cut under the same evaluation.
Only the identity rebate is needed for the loss inequality. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR Stage
namespace Tame.Aux
noncomputable section
variable [TapeTheory] {D : Script} (S : FS D) (j : S.menu)
  {X Y : S.states}

abbrev critical := (S.slot j).can j.val.width
def value (X : S.states) := (critical S j).price (S.realize j X)

theorem mask (h : S.Cheap X) : S.Mask j (S.realize j X) :=
  FS.Mask.view h.nice.toFine

theorem neutral_lift (h : S.Cheap X) :
    ∃ z, (S.V j.val.width).Neutral z ∧ (S.ev j j.val.width).map z = S.realize j X := by
  let q : Nat.Primes := ⟨2,by decide⟩
  refine ⟨S.readout q j.val.width X,S.neutral_readout ..,?_⟩
  apply eq_of_len_eq
  · rw [FS.readout,S.tape.read_cheap q _ h.raw]
    exact h.nice.toFine.ev_sat _ _
  · rw [Obj.Hom.len_map_of_injective (S.ev_bijective j).1,
      (S.grade_readout q j.val.width_pos.le).len_eq,(S.embed_realize j).len_eq]

theorem price_mono (hx : S.Cheap X) (hy : S.Cheap Y) (hxy : X ≤ Y) :
    value S j X ≤ value S j Y := by
  obtain ⟨z,hz,he⟩ := neutral_lift S j hy
  have h := (S.ev_integral j j.val.width).rebate z (S.realize j X) ∅ 0 (by simp)
  rw [Finset.sum_empty,WithBot.coe_zero,add_zero,add_zero,hz,zero_add,he,
    sup_eq_left.mpr ((S.embed_realize j).mono hxy)] at h
  have e := h.trans (add_le_of_nonpos_left ((S.neutral _).le _))
  rw [((mask S j hx).good.can _).price,((mask S j hy).good.can _).price] at e
  exact WithBot.coe_le_coe.mp e

@[simp] theorem value_bot : value S j ⊥ = 0 := by
  rw [value,(S.embed_realize j).toGrade.bot,WC.Bundle.price_bot]

@[simp] theorem value_top : value S j ⊤ = S.ordinary j := by
  rw [value,(S.embed_realize j).top,WC.Bundle.price_top]
  rfl

theorem value_nn (h : S.Cheap X) : 0 ≤ value S j X :=
  (value_bot S j).symm.trans_le (price_mono S j S.cheap_bot h bot_le)

theorem value_le (h : S.Cheap X) : value S j X ≤ S.ordinary j :=
  (price_mono S j h S.cheap_top le_top).trans_eq (value_top S j)

theorem price_rebate (hx : S.Cheap X) (hy : S.Cheap Y) (p : Nat.Primes) (d : ℝ) :
    let A := critical S j
    ∑ w : FinEmb D.K p, D.g⁻¹ * Terminal.loss (A.trace ⟨p,w⟩ d)
      (S.realize j X) (S.realize j Y) ≤
      value S j (X ⊓ Y) + value S j (X ⊔ Y) - value S j X - value S j Y := by
  let emb : FinEmb D.K p ↪ FinPlace D.K := ⟨fun v => ⟨p,v⟩,by intro; simp⟩
  have h := WC.Bundle.loss_rebate ((mask S j hx).good.can j.val.width)
    ((mask S j hy).good.can j.val.width) (Finset.univ.map emb) d
  rw [Finset.sum_map,← (S.embed_realize j).inf,← (S.embed_realize j).sup] at h
  intro A
  unfold value
  exact le_sub_iff_add_le.mpr (le_sub_iff_add_le.mpr
    ((le_of_eq (by rw [add_comm _ ((critical S j).price (S.realize j X)),add_comm _ ((critical S j).price (S.realize j Y)),← add_assoc]; rfl)).trans h))

end
end Tame.Aux
