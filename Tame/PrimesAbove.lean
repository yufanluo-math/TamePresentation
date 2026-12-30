module
public import Tame.ExactDifferent

@[expose] public section

/-! All places above a finite rational support, indexed without duplicates. -/
noncomputable section
namespace Tame
open NumberField IsDedekindDomain Module Real
open scoped NumberField
variable (K : Type*) [Field K] [NumberField K]

theorem finite_fibre (p : ℕ) : Set.Finite {v : PrimePlace K | residualPrime v = p} := by
  by_cases hp : p.Prime
  · have h := Nat.prime_iff_prime_int.mp hp
    have hn : Ideal.span {(p : ℤ)} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr h.ne_zero
    have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime h.ne_zero).mpr h).isMaximal hn
    apply Set.Finite.of_finite_image (f := fun v : PrimePlace K => v.asIdeal) _
      (fun _ _ _ _ e => HeightOneSpectrum.ext e)
    apply (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)).finite_toSet.subset
    rintro _ ⟨v,hv,rfl⟩
    change residualPrime v = p at hv
    apply (IsDedekindDomain.mem_primesOverFinset_iff hn _).mpr
    refine ⟨v.isPrime, (Ideal.liesOver_span_iff v.isPrime.ne_top h).mpr ?_⟩
    rw [map_natCast]
    exact (mem_prime_iff v p).mpr (dvd_of_eq hv)
  · have e : {v : PrimePlace K | residualPrime v = p} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hp ((show residualPrime v = p from hv) ▸ residualPrime_prime v)
    rw [e]
    exact Set.finite_empty

def placesAbove (p : ℕ) := (finite_fibre K p).toFinset

@[simp] theorem mem_above (v : PrimePlace K) (p : ℕ) :
    v ∈ placesAbove K p ↔ residualPrime v = p :=
  Set.Finite.mem_toFinset _

open scoped Classical

def overSupport (T : Finset ℕ) := T.biUnion (placesAbove K)

@[simp] theorem mem_overSupport (v : PrimePlace K) (T : Finset ℕ) :
    v ∈ overSupport K T ↔ residualPrime v ∈ T := by
  simp [overSupport]

lemma primes_disjoint (T : Finset ℕ) :
    (T : Set ℕ).PairwiseDisjoint (placesAbove K) := by
  intro p _ q _ h
  exact Finset.disjoint_left.mpr fun v hp hq => h
    (((mem_above K v p).mp hp).symm.trans ((mem_above K v q).mp hq))

lemma support_subset (T : Finset ℕ) : rationalSupport (overSupport K T) ⊆ T := by
  intro p hp
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  exact (mem_overSupport K v T).mp hv

end Tame
