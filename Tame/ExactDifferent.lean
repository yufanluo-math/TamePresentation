module
public import Tame.LocalDifferentNorm

@[expose] public section

/-! The exact root discriminant increment for arbitrary finite support. -/
noncomputable section
namespace Tame
open NumberField IsDedekindDomain Module Real
open scoped NumberField
attribute [local instance] FractionRing.liftAlgebra Ideal.Quotient.field
variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

variable [IsGalois K L]

def localLog (v : PrimePlace K) : ℝ :=
  (1 - (v.asIdeal.ramificationIdxIn (𝓞 L) : ℝ)⁻¹) * log v.asIdeal.absNorm

theorem exact_different (S : Finset (PrimePlace K)) (ht : Admissible K S L) :
    rootLog L - rootLog K =
      (1 / finrank ℚ K) * ∑ v ∈ S, localLog K L v := by
  have nz (v : PrimePlace K) : (Ideal.absNorm (diffPart K L v) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (part_nonzero K L v))
  have h : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have d : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [rootLog_tower K L,add_sub_cancel_left,different_product K L S ht,
    map_prod, Nat.cast_prod, log_prod (fun v _ => nz v), ← finrank_mul_finrank ℚ K L,
    Nat.cast_mul]
  simp_rw [part_log, localLog]
  rw [← Finset.mul_sum]
  field_simp

theorem exact_different_le (S : Finset (PrimePlace K)) (ht : Admissible K S L) :
    (1 / (finrank ℚ K : ℝ)) * (∑ v ∈ S, localLog K L v) ≤
      ∑ p ∈ rationalSupport S, log p := by
  rw [← exact_different K L S ht, ← log_supportProduct, sub_le_iff_le_add']
  exact rootLog_le_of_tame K L (supportProduct_pos S) (admissible_tameOver S ht)

end Tame
