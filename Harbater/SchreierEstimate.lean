module
public import Harbater.Generation

@[expose] public noncomputable section
namespace Harbater
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Tame Real NumberField Module
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- The unreduced estimate, before optimizing in n. -/
theorem schreier_count (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
        (S : Finset (PrimePlace K)), Admissible K S L →
      ∀ n : ℝ, 1 ≤ n →
        (Group.rank Gal(L/K) : ℝ) ≤ 1 + finrank ℚ K *
          (2 + 194 / n * (∑ p ∈ rationalSupport S, log p) + C * exp (2*n)) := by
  obtain ⟨F,hf⟩ := ground_exists K
  obtain ⟨C,hc,est⟩ := ground_count F
  refine ⟨C,hc,?_⟩
  intro L _ _ _ _ S ht n hn
  obtain ⟨E,h⟩ := join_exists F L
  let _ := h.inc.toAlgebra
  have := IsGalois.tower_top_of_isGalois ℚ F E
  have hT : TameOver F E (supportProduct (rationalize S)) := by
    rw [product_rationalize]
    exact h.relative hf (admissible_tameOver S ht)
  have he := est E _ hT n hn
  have hp : 0 < n := by linarith
  have hp' := size_nonneg (rationalize S)
  have hR := predecessor_bound (by positivity)
    (Lifting.sharp_rank twoGenerators outerSoluble (by positivity) he)
  rw [size,product_rationalize,log_supportProduct,← add_assoc] at hR
  let _ := (h.into IsAlgClosed.lift).toAlgebra
  refine (Nat.cast_le.mpr (rank_schreier_tower K L E)).trans ?_
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hR (by positivity))

#check @schreier_count
#print axioms schreier_count

end Harbater
