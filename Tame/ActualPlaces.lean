module
public import Tame.PacketMean
public import OAI.NumberTheory.ShaFiniteness.Op.VPlace

@[expose] public section

/-! Actual place weights, representatives and row partitions. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits NumberField
open scoped NumberField
namespace Tame.Table
noncomputable section
variable (t : Table)

abbrev V := VPlace t.L t.p

def emb (σ : t.J) : FinEmb t.L t.p := t.ι.comp σ.toRingHom

theorem emb_bijective : Function.Bijective t.emb := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro σ τ h
    ext x
    exact t.ι.injective (DFunLike.congr_fun h x)
  · exact (Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank ℚ t.L)).trans
      (Embeddings.card _ _).symm

def embEquiv : t.J ≃ FinEmb t.L t.p := Equiv.ofBijective _ t.emb_bijective

def atPlace (σ : t.J) : t.V := VPlace.mk (t.emb σ)
def labelPlace (v : t.V) : t.J := t.embEquiv.symm v.rep

theorem at_rep (v : t.V) : t.atPlace (t.labelPlace v) = v := by
  change VPlace.mk (t.embEquiv (t.embEquiv.symm v.rep)) = v
  rw [Equiv.apply_symm_apply,VPlace.mk_rep]

def g (v : t.V) : t.Γ := (t.row (t.labelPlace v))⁻¹

theorem g_width (v : t.V) : Nat.card (Set.range (t.g v)) ≤ t.m :=
  t.row_width _

theorem g_partition (σ : t.J) :
    entryPartition (t.g (t.atPlace σ)) = entryPartition (t.row σ)⁻¹ := by
  apply t.row_partition
  exact VPlace.mk_eq_mk.mp (t.at_rep (t.atPlace σ))

theorem weights : Polar.Weights (VPlace.weight (K := t.L) (p := t.p)) :=
  ⟨fun v => v.weight_pos.le,VPlace.sum_weight⟩

theorem average (f : t.V → ℝ) :
    ∑ v, v.weight * f v = (∑ σ : t.J, f (t.atPlace σ)) / Nat.card t.J := by
  rw [VPlace.sum_weight_mul,Nat.card_congr t.embEquiv,Nat.card_eq_fintype_card]
  exact congrArg (fun z : ℝ => z / Fintype.card (FinEmb t.L t.p))
    (Equiv.sum_comp t.embEquiv (fun v => f (VPlace.mk v))).symm

end
end Tame.Table
