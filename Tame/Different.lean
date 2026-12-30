module
public import Tame.TameField
public import TauCeti.RingTheory.DedekindDomain.Different

@[expose] public section

/-! The tame different bound as an ideal divisibility. It suffices that the
integer N vanish at all base primes which ramify. This statement also handles
N = 1 and arbitrary ramification of the base over the rationals. -/
open NumberField IsDedekindDomain
open scoped NumberField
attribute [local instance] FractionRing.liftAlgebra Ideal.Quotient.field

namespace Tame

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

def TameOver (N : ℕ) : Prop :=
  ∀ (v : PrimePlace K) (w : PrimePlace L), w.asIdeal.LiesOver v.asIdeal →
    ((w.asIdeal.ramificationIdx (𝓞 K) : ℕ) : (𝓞 K) ⧸ v.asIdeal) ≠ 0 ∧
    (w.asIdeal.ramificationIdx (𝓞 K) = 1 ∨ (N : 𝓞 K) ∈ v.asIdeal)

theorem tame_local_different (v : PrimePlace K) (w : PrimePlace L)
    [w.asIdeal.LiesOver v.asIdeal]
    (ht : ((w.asIdeal.ramificationIdx (𝓞 K) : ℕ) : (𝓞 K) ⧸ v.asIdeal) ≠ 0) :
    multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 L)) =
      w.asIdeal.ramificationIdx (𝓞 K) - 1 := by
  apply (TauCeti.multiplicity_differentIdeal_eq_ramificationIdx_sub_one_iff
    (𝓞 K) (p := v.asIdeal) w.asIdeal).mpr
  exact ⟨by infer_instance,ht⟩

omit [NumberField K] in
theorem prime_pow_dvd_extension (v : PrimePlace K) (w : PrimePlace L)
    [w.asIdeal.LiesOver v.asIdeal] :
    w.asIdeal ^ w.asIdeal.ramificationIdx (𝓞 K) ∣
      v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) := by
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]
  exact Ideal.dvd_iff_le.mpr Ideal.le_pow_ramificationIdx'

theorem tame_different_dvd {N : ℕ} (ht : TameOver K L N) :
    differentIdeal (𝓞 K) (𝓞 L) ∣ Ideal.span {(N : 𝓞 L)} := by
  have hn : differentIdeal (𝓞 K) (𝓞 L) ≠ 0 := differentIdeal_ne_bot
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hn).mpr
  intro P hp
  let w : PrimePlace L := ⟨P,Ideal.isPrime_of_prime hp,hp.ne_zero⟩
  let v : PrimePlace K := HeightOneSpectrum.under (𝓞 K) w
  have hw : w.asIdeal.LiesOver v.asIdeal := Ideal.over_under _
  obtain ⟨htame, hun⟩ := ht v w hw
  rw [(FiniteMultiplicity.of_prime_left hp hn).emultiplicity_eq_multiplicity,
    ← pow_dvd_iff_le_emultiplicity]
  change w.asIdeal ^ multiplicity w.asIdeal (differentIdeal (𝓞 K) (𝓞 L)) ∣ _
  rw [tame_local_different K L v w htame]
  rcases hun with he | hN
  · rw [he, Nat.sub_self, pow_zero]
    exact one_dvd _
  · apply (pow_dvd_pow w.asIdeal (Nat.sub_le _ 1)).trans
    refine (prime_pow_dvd_extension K L v w).trans (Ideal.dvd_iff_le.mpr ?_)
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 L)) hN

theorem absNorm_different_dvd {N : ℕ} (ht : TameOver K L N) :
    (differentIdeal (𝓞 K) (𝓞 L)).absNorm ∣ N ^ Module.finrank ℚ L := by
  have h := map_dvd Ideal.absNorm (tame_different_dvd K L ht)
  rwa [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at h

end Tame
