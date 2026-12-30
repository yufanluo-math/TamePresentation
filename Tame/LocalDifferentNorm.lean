module
public import Tame.DifferentProduct

@[expose] public section

/-! Galois orbits convert the exponent in the relative different
into the factor 1 - 1/e in the root discriminant formula. -/
noncomputable section
namespace Tame
open NumberField IsDedekindDomain Module Real
open scoped NumberField
attribute [local instance] FractionRing.liftAlgebra Ideal.Quotient.field
variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

variable [IsGalois K L]

lemma part_norm (v : PrimePlace K) :
    Ideal.absNorm (diffPart K L v) =
      ((v.asIdeal.absNorm ^ v.asIdeal.inertiaDegIn (𝓞 L)) ^
        (v.asIdeal.ramificationIdxIn (𝓞 L) - 1)) ^
          (v.asIdeal.primesOver (𝓞 L)).ncard := by
  have : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K L
  rw [diffPart,map_prod,← IsDedekindDomain.coe_primesOverFinset v.ne_bot,
    Set.ncard_coe_finset, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro P hP
  obtain ⟨hp,ho⟩ := over_prime K L v hP
  have := Ideal.isPrime_of_prime hp
  rw [map_pow, Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal P Gal(L/K),
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P Gal(L/K),
    Ideal.absNorm_pow_inertiaDeg]

lemma part_log (v : PrimePlace K) :
    log (Ideal.absNorm (diffPart K L v)) =
      finrank K L * ((1 - ((v.asIdeal.ramificationIdxIn (𝓞 L) : ℝ))⁻¹) *
        log v.asIdeal.absNorm) := by
  have : IsGaloisGroup Gal(L/K) (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ K L
  have hn : v.asIdeal.ramificationIdxIn (𝓞 L) ≠ 0 :=
    Ideal.ramificationIdxIn_ne_zero Gal(L/K)
  have e := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 L) Gal(L/K)
  rw [IsGalois.card_aut_eq_finrank] at e
  rw [part_norm, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow, log_pow,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one, ← e,
    Nat.cast_mul, Nat.cast_mul]
  have he : (v.asIdeal.ramificationIdxIn (𝓞 L) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

end Tame
