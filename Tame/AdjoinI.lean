module
public import Tame.RootBound
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! Adjoining a square root of minus one costs at most log 2 in the root
discriminant, including when the extension is trivial. -/

open Polynomial NumberField IntermediateField
open scoped NumberField IntermediateField

namespace Tame

variable (L : Type*) [Field L] [NumberField L]
    (F : Type*) [Field F] [NumberField F] [Algebra L F]

theorem imaginary_different (x : 𝓞 F) (hsq : x ^ 2 = -1)
    (hgen : Algebra.adjoin L ({(x : F)} : Set F) = ⊤) :
    differentIdeal (𝓞 L) (𝓞 F) ∣ Ideal.span {(2 : 𝓞 F)} := by
  have hx : IsIntegral (𝓞 L) x := Algebra.IsIntegral.isIntegral _
  have hd := aeval_derivative_mem_differentIdeal (𝓞 L) L F x hgen
  have hp : aeval x (X^2 + 1 : Polynomial (𝓞 L)) = 0 := by
    rw [map_add, map_pow, aeval_X, map_one, hsq, neg_add_cancel]
  obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd hx hp
  have hu : aeval x (derivative (X^2 + 1 : Polynomial (𝓞 L))) ∈
      differentIdeal (𝓞 L) (𝓞 F) := by
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ hd
  have he : 2 * x ∈ differentIdeal (𝓞 L) (𝓞 F) := by
    simpa only [map_add, derivative_X_pow, derivative_one, add_zero, Nat.cast_two,
      Nat.reduceSub, pow_one, map_mul, aeval_C, map_ofNat, aeval_X] using hu
  apply Ideal.dvd_iff_le.mpr
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  have hn := (differentIdeal (𝓞 L) (𝓞 F)).neg_mem
    (Ideal.mul_mem_right x _ he)
  rwa [mul_assoc, ← pow_two, hsq, mul_neg_one, neg_neg] at hn

theorem rootLog_imaginary (x : F) (hsq : x ^ 2 = -1)
    (hgen : Algebra.adjoin L ({x} : Set F) = ⊤) :
    rootLog F ≤ rootLog L + Real.log 2 := by
  have hint : IsIntegral ℤ x :=
    IsIntegral.of_pow (n := 2) (by decide) (by rw [hsq]; exact isIntegral_one.neg)
  let y : 𝓞 F := ⟨x,hint⟩
  have he : y ^ 2 = -1 := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_neg,
      map_one]
    exact hsq)
  have hd := map_dvd Ideal.absNorm (imaginary_different L F y he hgen)
  rw [show (2 : 𝓞 F) = ((2 : ℕ) : 𝓞 F) by norm_num, Ideal.absNorm_span_natCast,
    RingOfIntegers.rank] at hd
  simpa only [Nat.cast_two] using
    rootLog_le_of_uniform_different L F (N := 2) (by decide) hd

theorem normal_imaginary [IsGalois ℚ L] {Ω : Type*} [Field Ω] [Algebra L Ω]
    [CharZero Ω] [Normal ℚ Ω] (x : Ω) (hsq : x ^ 2 = -1) :
    Normal ℚ (adjoin L ({x} : Set Ω)) := by
  let U := adjoin L ({x} : Set Ω)
  have h : Normal ℚ (U.restrictScalars ℚ) := by
    apply IntermediateField.normal_iff_forall_map_le'.mpr
    intro σ y hy
    obtain ⟨z,hz,rfl⟩ := hy
    change σ z ∈ U
    change z ∈ adjoin L ({x} : Set Ω) at hz
    refine IntermediateField.adjoin_induction L (motive := fun a _ => σ a ∈ U)
      ?_ ?_ ?_ ?_ ?_ hz
    · intro a ha
      have hax : a = x := ha
      subst a
      have he : (σ x)^2 = x^2 := by rw [← map_pow, hsq, map_neg, map_one]
      have hx : x ∈ U := mem_adjoin_simple_self L x
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h' | h'
      · rw [h']; exact hx
      · rw [h']; exact U.neg_mem hx
    · intro a
      rw [← AlgEquiv.restrictNormal_commutes σ L a]
      exact U.algebraMap_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact U.add_mem ha hb
    · intro a _ ha
      rw [map_inv₀]
      exact U.inv_mem ha
    · intro a b _ _ ha hb
      rw [map_mul]
      exact U.mul_mem ha hb
  exact h

universe u

theorem extension_with_i (K : Type u) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra K E)
      (_ : IsGalois ℚ E), (∃ i : E, i ^ 2 = -1) ∧ rootLog E ≤ rootLog K + Real.log 2 := by
  let Ω := AlgebraicClosure K
  have halg : IsAlgClosure ℚ Ω :=
    ⟨AlgebraicClosure.isAlgClosed K, Algebra.IsAlgebraic.trans ℚ K _⟩
  have : Normal ℚ Ω := IsAlgClosure.normal ℚ _
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) (n := 2) (by decide)
  let E := adjoin K ({x} : Set Ω)
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral _
  have hf : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hint
  have hn : NumberField E := NumberField.of_module_finite K _
  have hnor : Normal ℚ E := normal_imaginary K x hx
  have hg : IsGalois ℚ E := ⟨⟩
  let y : E := AdjoinSimple.gen K x
  have hy : y ^ 2 = -1 := by
    apply E.val.injective
    rw [map_pow, map_neg, map_one]
    exact hx
  have hgen : Algebra.adjoin K ({y} : Set E) = ⊤ :=
    (IntermediateField.adjoin.powerBasis hint).adjoin_gen_eq_top
  exact ⟨E,inferInstance,hn,inferInstance,hg,⟨y,hy⟩,rootLog_imaginary K E y hy hgen⟩

end Tame
