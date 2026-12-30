module
public import Harbater.Generation
public import Tame.ContinuousBound

@[expose] public noncomputable section
namespace Harbater
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Tame Real NumberField Module
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

lemma rational_over {U : Finset ℕ} (hu : ∀ p ∈ U, Nat.Prime p) :
    rationalSupport (overSupport ℚ U) = U := by
  apply Finset.Subset.antisymm (support_subset ℚ U)
  intro p hp
  let v := rational ⟨p,hu p hp⟩
  have e : residualPrime v = p := rational_prime _
  exact Finset.mem_image.mpr ⟨v,(mem_overSupport ℚ v U).mpr (e.symm ▸ hp),e⟩

/-- Counting over an arbitrary fixed ground field.  The extension in the
numerator is Galois over the rationals.  The ramification hypothesis is
only relative to the fixed field.  The parameter n may even be real. -/
theorem count (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois ℚ L]
      (U : Finset ℕ), (∀ p ∈ U, Nat.Prime p) →
      TameOver K L (∏ p ∈ U, p) →
      ∀ (A : Type*) [Group A] [Finite A] [Nontrivial A] (ρ : Gal(L/ℚ) →* MulAut A)
        (n : ℝ), 1 ≤ n →
      log (Nat.card (Tame.Z1 ρ)) / log (Nat.card A) ≤
        194 / n * (∑ p ∈ U, log p) + C * exp (2*n) := by
  obtain ⟨F,hf⟩ := ground_exists K
  obtain ⟨C,hc,est⟩ := ground_count F
  refine ⟨C,hc,?_⟩
  intro L _ _ _ _ U hu ht A _ _ _ ρ n hn
  obtain ⟨E,h⟩ := join_exists F L
  let _ := h.inc.toAlgebra
  have := IsGalois.tower_top_of_isGalois ℚ F E
  have := IsGalois.tower_top_of_isGalois ℚ K L
  have hT : TameOver F E (supportProduct (overSupport ℚ U)) := by
    rw [supportProduct,rational_over hu]
    exact h.relative hf ht
  have he := est E _ hT n hn
  rw [size,log_supportProduct,rational_over hu] at he
  let _ := (h.into IsAlgClosed.lift).toAlgebra
  let f : E.G →* Gal(L/ℚ) := AlgEquiv.restrictNormalHom L
  have hs : Function.Surjective f := AlgEquiv.restrictNormalHom_surjective E
  have : Nonempty (Tame.Z1 ρ) := ⟨⟨fun _ => 1,fun _ _ => by simp⟩⟩
  have pos : 1 < (Nat.card A : ℝ) := by exact_mod_cast Finite.one_lt_card (α := A)
  apply (div_le_iff₀ (log_pos pos)).mpr
  exact (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Tame.Z1.card_le_inflate ρ f hs))).trans (he.any_coeff (ρ.comp f))

#print axioms count
#check @count

end Harbater
