module
public import Harbater.EpsilonSpace

@[expose] public noncomputable section
namespace Harbater.Relations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.Common BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 1800000
open Tame
open scoped LocalNorm
open CRep.TopDuality
variable {K : Type} [Field K] [NumberField K] [Places K]
  {T : Finset Nat.Primes} {p : Nat.Primes} {S : Finset (PrimePlace K)}

open NumberField InfinitePlace

variable [Fintype (IPlace K)] (M : CRep ℤ (Gtame K S)) [Finite M] [DiscreteTopology M]

abbrev epsilon (M : CRep ℤ (Gtame K S)) (p : Nat.Primes) :=
  dim p (epsilonSpace (extendTo M p) (.canon K) (above S p) (testAt (T:=enlarged S p) S p))

def archSum (M : CRep ℤ (Gtame K S)) (p : Nat.Primes) :=
  ∑ v : IPlace K, dim p (((extendTo M p).loc (.canon K) (.infinite v)).H 0)

omit [DiscreteTopology M] in
lemma correction_dim (k : KilledBy p.val M) :
    correction M p = p.val ^ (archSum M p + epsilon M p) := by
  rw [correction,exceptional,epsilon_card _ _ (above S p) _ (show KilledBy p.val (extendTo M p) from k),
    pow_add,mul_comm]
  apply congrArg (· * _)
  unfold archProduct archSum
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro v _
  let Y := (extendTo M p).loc (.canon K) (.infinite v)
  have : Finite (Y.H 0) := Finite.of_equiv _ Y.h0Equiv.symm.toEquiv
  exact cohom_card (M:=Y) k 0

/-- Proposition on truncated Euler characteristics, in dimensions. -/
theorem proposition_chi_dim (k : KilledBy p.val M) :
    Finite (M.H 0) ∧ Finite (M.H 1) ∧ Finite (M.H 2) ∧
    chi p M ≤ (archSum M p : ℤ) + epsilon M p ∧
    chi p M ≤ ((archNumber K : ℤ) + 1) * dim p M ∧
    ((0 < nrRealPlaces K ∨ ∃ v : FPlace K, v.toPrime ∈ S ∧ v.p ≠ p) →
      chi p M ≤ (archNumber K : ℤ) * dim p M) := by
  obtain ⟨a,b,c,h,l,t⟩ := proposition_chi M k
  rw [cohom_card k 0,cohom_card k 1,cohom_card k 2,correction_dim M k,
    ← pow_add,← pow_add,pow_le_pow_iff_right₀ p.prop.one_lt] at h
  have z (n : ℕ) (e : correction M p ≤ Nat.card M ^ n) :
      chi p M ≤ (n : ℤ) * dim p M := by
    rw [correction_dim M k,card_dim k,← pow_mul,pow_le_pow_iff_right₀ p.prop.one_lt,
      Nat.mul_comm] at e
    unfold chi
    omega
  refine ⟨a,b,c,?_,?_,fun u => z _ (t u)⟩
  · unfold chi; omega
  · simpa using z _ l

#print axioms proposition_chi_dim
#check @proposition_chi_dim

/-- Every number field has its canonical choices of places. -/
theorem euler (K : Type) [Field K] [NumberField K] (S : Finset (PrimePlace K))
    (p : Nat.Primes) (M : CRep ℤ (Gtame K S)) [Finite M] [DiscreteTopology M]
    (k : KilledBy p.val M) :
    letI : Places K := Places.canonical K
    letI : Fintype (IPlace K) := Fintype.ofFinite _
    Finite (M.H 0) ∧ Finite (M.H 1) ∧ Finite (M.H 2) ∧
    chi p M ≤ (archSum M p : ℤ) + epsilon M p ∧
    chi p M ≤ ((archNumber K : ℤ) + 1) * dim p M ∧
    ((0 < nrRealPlaces K ∨ ∃ v : FPlace K, v.toPrime ∈ S ∧ v.p ≠ p) →
      chi p M ≤ (archNumber K : ℤ) * dim p M) := by
  let : Places K := Places.canonical K
  let := Fintype.ofFinite (IPlace K)
  exact proposition_chi_dim M k

#print axioms euler
#check @euler

end Harbater.Relations
