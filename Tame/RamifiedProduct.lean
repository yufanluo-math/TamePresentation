module
public import Tame.Different
public import Tame.RootBound
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Nat.PrimeFin

@[expose] public section

/-!
An integral version of the bound on the product of rational ramified primes:
the degree-th power of the radical divides the square of the discriminant.
-/
open NumberField Module
open scoped NumberField
attribute [local instance] FractionRing.liftAlgebra

namespace Tame

variable (F : Type*) [Field F] [NumberField F] [IsGalois ℚ F]

theorem ramified_all {r : ℕ} (hp : r.Prime) (hr : r ∣ (discr F).natAbs)
    (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver (Ideal.span {(r : ℤ)})] :
    2 ≤ P.ramificationIdx ℤ := by
  let p := Ideal.span {(r : ℤ)}
  have hG : IsGaloisGroup Gal(F/ℚ) ℤ (𝓞 F) :=
    IsGaloisGroup.of_isFractionRing _ _ _ ℚ F
  have hne : P.ramificationIdx ℤ ≠ 1 := by
    intro he
    apply (NumberField.not_dvd_discr_iff_isUnramifiedIn F (𝓞 F)
      (Nat.prime_iff_prime_int.mp hp)).mpr _ (Int.natCast_dvd.mpr hr)
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro Q hQ hQp
    exact (Ideal.ramificationIdx_eq_of_isGaloisGroup p Q P Gal(F/ℚ)).trans he
  have := P.ramificationIdx_pos ℤ
  omega

theorem ramified_span_dvd {r : ℕ} (hp : r.Prime) (hr : r ∣ (discr F).natAbs) :
    Ideal.span {(r : 𝓞 F)} ∣ differentIdeal ℤ (𝓞 F) ^ 2 := by
  let p := Ideal.span {(r : ℤ)}
  have hprime : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpb : p ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hprime.ne_zero
  have hpm : p.IsMaximal := (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
    |>.isMaximal hpb
  have hmap : p.map (algebraMap ℤ (𝓞 F)) = Ideal.span {(r : 𝓞 F)} := by
    rw [show p = Ideal.span {(r : ℤ)} from rfl, Ideal.map_span, Set.image_singleton, map_natCast]
  have hm : p.map (algebraMap ℤ (𝓞 F)) ≠ 0 := by
    rw [hmap]
    exact Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [← hmap]
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hm).mpr
  intro P hP
  have hi : P.IsPrime := Ideal.isPrime_of_prime hP
  by_cases hd : P ∣ p.map (algebraMap ℤ (𝓞 F))
  · have hov : P.LiesOver p := by
      apply (Ideal.liesOver_span_iff hi.ne_top hprime).mpr
      exact Ideal.le_of_dvd hd (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
    have he : 2 ≤ P.ramificationIdx ℤ := ramified_all F hp hr P
    rw [(FiniteMultiplicity.of_prime_left hP hm).emultiplicity_eq_multiplicity,
      ← Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity hm hi,
      Ideal.ramificationIdx'_eq_ramificationIdx p P hpb,
      ← pow_dvd_iff_le_emultiplicity]
    have he' := TauCeti.ramificationIdx_sub_one_le_multiplicity_differentIdeal ℤ P
    have hw := (TauCeti.pow_dvd_differentIdeal_iff_le_multiplicity ℤ hi.ne_top).mpr he'
    have hb := pow_dvd_pow_of_dvd hw 2
    rw [← pow_mul] at hb
    exact (pow_dvd_pow P (by omega : P.ramificationIdx ℤ ≤ (P.ramificationIdx ℤ - 1) * 2)).trans hb
  · have hzero : emultiplicity P (Ideal.map (algebraMap ℤ (𝓞 F)) p) = 0 :=
      le_antisymm (not_lt.mp (mt dvd_iff_emultiplicity_pos.mp hd)) (zero_le)
    rw [hzero]
    exact zero_le

theorem ramified_pow_dvd {r : ℕ} (hp : r.Prime) (hr : r ∣ (discr F).natAbs) :
    r ^ finrank ℚ F ∣ (discr F).natAbs ^ 2 := by
  have h := map_dvd Ideal.absNorm (ramified_span_dvd F hp hr)
  rwa [Ideal.absNorm_span_natCast, RingOfIntegers.rank, map_pow, absNorm_differentIdeal F] at h

noncomputable def ramifiedProduct := ∏ r ∈ (discr F).natAbs.primeFactors, r

omit [IsGalois ℚ F] in
theorem ramifiedProduct_pos : 0 < ramifiedProduct F :=
  Finset.prod_pos fun _ hm => (Nat.mem_primeFactors.mp hm).1.pos

theorem ramifiedProduct_pow_dvd :
    ramifiedProduct F ^ finrank ℚ F ∣ (discr F).natAbs ^ 2 := by
  rw [ramifiedProduct, ← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq he
    have hc := (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1).mpr he
    exact Nat.coprime_iff_isRelPrime.mp ((hc.pow_left _).pow_right _)
  · intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact ramified_pow_dvd F hp hd

theorem log_ramifiedProduct :
    Real.log (ramifiedProduct F) ≤ 2 * rootLog F := by
  have h := Nat.le_of_dvd (pow_pos (absDiscr_pos F) _) (ramifiedProduct_pow_dvd F)
  have hlog := Real.log_le_log
    (pow_pos (Nat.cast_pos (α := ℝ) |>.mpr (ramifiedProduct_pos F)) (finrank ℚ F))
    (show (ramifiedProduct F : ℝ) ^ finrank ℚ F ≤ ((discr F).natAbs : ℝ) ^ 2 by
      exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow, Nat.cast_two] at hlog
  rw [rootLog, ← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr finrank_pos), mul_comm]
  exact hlog

end Tame
