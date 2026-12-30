module
public import Harbater.ArchBound

@[expose] public noncomputable section
namespace Harbater.Relations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.Common BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory
open Tame BSD.GalAbs
open scoped LocalNorm PlaceNorm NumberField
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 930000
variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset (PrimePlace K)} {T : Finset Nat.Primes} {p : Nat.Primes}
open NumberField InfinitePlace

variable [Fintype (IPlace K)]
variable (M : CRep ℤ (Gtame K S)) [Finite M] [DiscreteTopology M]

abbrev enlarged (S : Finset (PrimePlace K)) (p : Nat.Primes) := insert p (carrier S)
omit [Places K] [Fintype (IPlace K)] in
lemma incl (S : Finset (PrimePlace K)) (p : Nat.Primes) : carrier S ⊆ enlarged S p :=
  Finset.subset_insert _ _
omit [Places K] [Fintype (IPlace K)] in
lemma above (S : Finset (PrimePlace K)) (p : Nat.Primes) : p ∈ enlarged S p :=
  Finset.mem_insert_self _ _

abbrev extendTo (p : Nat.Primes) := M.res (restrictTame (incl S p))

/-- The actual kernel whose dimension is the correction term. -/
abbrev exceptional (p : Nat.Primes) := epsilonKernel (extendTo M p) (.canon K)
  (SupportedOn.prime (above S p)) (testAt (T:=enlarged S p) S p)

abbrev correction (p : Nat.Primes) :=
  Nat.card (exceptional M p) * archProduct (extendTo M p) (.canon K)

omit [DiscreteTopology M] in
lemma correction_bound (hk : KilledBy p.val M) :
    correction M p ≤ Nat.card M ^ (archNumber K + 1) := by
  rw [pow_succ',correction]
  exact Nat.mul_le_mul (epsilon_at_most _ _ _ _ hk) (arch_bound _ _)

lemma correction_strong (hk : KilledBy p.val M)
    (imp : 0 < nrRealPlaces K ∨ ∃ v : FPlace K, v.toPrime ∈ S ∧ v.p ≠ p) :
    correction M p ≤ Nat.card M ^ archNumber K := by
  let h := above S p
  let A := extendTo M p
  let b := testAt (T:=enlarged S p) S p
  rcases imp with hr|⟨v,hv,hvp⟩
  · obtain ⟨v,hv⟩ := real_exists hr
    exact save_real A (.canon K) h hk b v hv id
  · have u := incl S p (prime_mem v hv)
    exact save_finite A (.canon K) h b v u
      (fun h => h.elim hvp (fun e => e hv))

lemma raw_euler (hk : KilledBy p.val M) :
    Finite (M.H 2) ∧ Nat.card (M.H 2) * Nat.card M ≤ Nat.card M.Z1 * correction M p := by
  let := Fintype.ofFinite (SPlace K (enlarged S p))
  let A := extendTo M p
  let r := Ref.canon K
  have h := global_count (M:=M) (incl S p) (above S p) hk (archProduct A r)
    (place_product A r hk S).le
  rw [epsilon_equation _ _ (SupportedOn.prime (above S p)) _ hk,mul_assoc] at h
  exact h

omit [Fintype (IPlace K)] in
lemma finite_low (hk : KilledBy p.val M) : Finite (M.H 0) ∧ Finite (M.H 1) := by
  let A := extendTo M p
  have f := A.finite_H1_global (hk.admissible (SupportedOn.prime (above S p)))
  have := A.finite_Z1
  have z : Finite M.Z1 := Finite.of_injective _ (M.restZ1_injective _
    (restrictTame_surj (incl S p)))
  have t : Finite M.H1 := Finite.of_surjective _ (H1.mk_surjective (M:=M))
  exact ⟨Finite.of_equiv _ M.h0Equiv.symm.toEquiv,Finite.of_equiv _ M.h1Equiv.symm.toEquiv⟩

/-- The comparison in the manuscript, in multiplicative cardinalities.
For coefficients killed by p, taking logarithms to base p gives dimensions. -/
theorem proposition_chi (hk : KilledBy p.val M) :
    Finite (M.H 0) ∧ Finite (M.H 1) ∧ Finite (M.H 2) ∧
    Nat.card (M.H 0) * Nat.card (M.H 2) ≤ Nat.card (M.H 1) * correction M p ∧
    correction M p ≤ Nat.card M ^ (archNumber K + 1) ∧
    ((0 < nrRealPlaces K ∨ ∃ v : FPlace K, v.toPrime ∈ S ∧ v.p ≠ p) →
      correction M p ≤ Nat.card M ^ archNumber K) := by
  obtain ⟨f0,f1⟩ := finite_low M hk
  obtain ⟨f2,he⟩ := raw_euler M hk
  refine ⟨f0,f1,f2,?_,correction_bound M hk,correction_strong M hk⟩
  apply le_of_mul_le_mul_right _ (Nat.card_pos (α:=M))
  calc
    _ = Nat.card (M.H 0) * (Nat.card (M.H 2) * Nat.card M) := by ac_rfl
    _ ≤ Nat.card (M.H 0) * (Nat.card M.Z1 * correction M p) := Nat.mul_le_mul_left _ he
    _ = _ := by rw [← mul_assoc,← card_one]; ac_rfl

#print axioms raw_euler
#print axioms proposition_chi

end Harbater.Relations
