module
public import Tame.Different
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

/-! A single integer recording exactly the rational primes below the allowed
finite support, without multiplicity. -/

open NumberField IsDedekindDomain
open scoped NumberField
attribute [local instance] Ideal.Quotient.field

namespace Tame
variable {K L : Type*} [Field K] [Field L]

noncomputable def residualPrime (v : PrimePlace K) : ℕ := ringChar ((𝓞 K) ⧸ v.asIdeal)

theorem mem_prime_iff (v : PrimePlace K) (n : ℕ) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ residualPrime v ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec]
  rfl

theorem residualPrime_mem (v : PrimePlace K) : (residualPrime v : 𝓞 K) ∈ v.asIdeal :=
  (mem_prime_iff v _).mpr dvd_rfl

theorem mem_prime_over [Algebra K L] (v : PrimePlace K) (w : PrimePlace L)
    [w.asIdeal.LiesOver v.asIdeal] (n : ℕ) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ (n : 𝓞 L) ∈ w.asIdeal := by
  rw [w.asIdeal.over_def v.asIdeal, Ideal.mem_under, map_natCast]

theorem residualPrime_over [Algebra K L] (v : PrimePlace K) (w : PrimePlace L)
    [w.asIdeal.LiesOver v.asIdeal] : residualPrime w = residualPrime v := by
  apply Nat.dvd_antisymm
  · exact (mem_prime_iff w _).mp ((mem_prime_over v w _).mp (residualPrime_mem v))
  · exact (mem_prime_iff v _).mp ((mem_prime_over v w _).mpr (residualPrime_mem w))

variable [NumberField K]

theorem residualPrime_prime (v : PrimePlace K) : (residualPrime v).Prime :=
  CharP.prime_ringChar _

noncomputable def rationalSupport (S : Finset (PrimePlace K)) : Finset ℕ :=
  S.image residualPrime

noncomputable def supportProduct (S : Finset (PrimePlace K)) : ℕ :=
  ∏ p ∈ rationalSupport S, p

theorem supportProduct_pos (S : Finset (PrimePlace K)) : 0 < supportProduct S := by
  apply Finset.prod_pos
  intro p hp
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
  exact (residualPrime_prime v).pos

omit [NumberField K] in
theorem supportProduct_mem {S : Finset (PrimePlace K)} {v : PrimePlace K}
    (hv : v ∈ S) : (supportProduct S : 𝓞 K) ∈ v.asIdeal :=
  (mem_prime_iff _ _).mpr (Finset.dvd_prod_of_mem id (Finset.mem_image_of_mem _ hv))

variable [NumberField L] [Algebra K L]

omit [NumberField K] in
theorem admissible_tameOver (S : Finset (PrimePlace K)) (h : Admissible K S L) :
    TameOver K L (supportProduct S) := by
  intro v w hw
  obtain ⟨he,ht⟩ := h v w hw
  by_cases hv : v ∈ S
  · exact ⟨ht, Or.inr (supportProduct_mem hv)⟩
  · exact ⟨ht, Or.inl (he hv)⟩

end Tame
