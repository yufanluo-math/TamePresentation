module
public import Tame.IndexTransfer
public import Tame.SupportLayers

@[expose] public section

/-! Uniform cocycle control over a general base, and a second proof
of the solvable case that is independent of both group-theoretic inputs. -/
namespace Tame
open Module Lifting Real
universe u
variable (K : Type u) [Field K] [NumberField K] (S : Finset (PrimePlace K))

noncomputable def relativeCap (C : ℝ) :=
  C * (1 + rootLog (absoluteClosure K) + log (supportProduct S)) * finrank ℚ K

lemma relativeCap_nonneg {C : ℝ} (hc : 0 ≤ C) : 0 ≤ relativeCap K S C := by
  have hp : 1 ≤ (supportProduct S : ℝ) := by exact_mod_cast supportProduct_pos S
  exact mul_nonneg (mul_nonneg hc (add_nonneg
    (add_nonneg zero_le_one (rootLog_nonneg _)) (log_nonneg hp))) (Nat.cast_nonneg _)

theorem relative_cocycles {C : ℝ} (hc : 0 ≤ C) (h : CocycleEstimate.{u,u} C)
    (E : Type u) [Field E] [NumberField E] [Algebra K E] [IsGalois K E]
    (he : Admissible K S E) :
    LogBound Gal(E/K) (relativeCap K S C) := by
  let L := absoluteClosure E
  have hd : rootLog L ≤ rootLog (absoluteClosure K) + log (supportProduct S) :=
    absoluteClosure_bound (supportProduct_pos S) (admissible_tameOver S he)
  have hb := tower_cocycles K E L (c := C*(1+rootLog L)) (h L)
  intro A _ _ ρ
  have hp : (1:ℝ) ≤ Nat.card A := by exact_mod_cast Nat.card_pos (α := A)
  apply (hb A ρ).trans
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ hc) (Nat.cast_nonneg _)) (log_nonneg hp)
  linarith only [hd]

theorem generated_of_relative {C : ℝ} (hc : 0 ≤ C) (h : CocycleEstimate.{u,u} C)
    (E : Type u) [Field E] [Algebra K E] [IsGalois K E]
    (f : E →ₐ[K] tameField K S) {d : ℕ}
    (hr : ∀ L : FiniteGaloisIntermediateField K E,
        LogBound Gal(L/K) (relativeCap K S C) → Group.rank Gal(L/K) ≤ d) :
    GeneratedBy Gal(E/K) d := by
  apply (galois_generatedBy_iff _).mpr
  intro L
  have : NumberField L := NumberField.of_module_finite K L
  apply hr L
  apply relative_cocycles K S hc h
  exact admissible_of_embedding K S (f.comp L.toIntermediateField.val)

theorem solvable_generated {C : ℝ} (hc : 0 ≤ C) (h : CocycleEstimate.{u,u} C)
    (E : Type u) [Field E] [Algebra K E] [IsGalois K E]
    (f : E →ₐ[K] tameField K S)
    (hs : ∀ L : FiniteGaloisIntermediateField K E, Group.IsSolvable Gal(L/K)) :
    GeneratedBy Gal(E/K) ⌈1 + relativeCap K S C⌉₊ := by
  apply generated_of_relative K S hc h E f
  intro L hl
  have := hs L
  exact (Nat.cast_le (α := ℝ)).mp
    ((rank_solvable (relativeCap_nonneg K S hc) hl).trans (Nat.le_ceil _))

end Tame
