module
public import Harbater.Rational
public import Mathlib.Data.Nat.Squarefree

@[expose] public noncomputable section
namespace Harbater
open Tame Real NumberField
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The finite primes in Harbater's S(N). The definition of Gtame allows
    all ramification at infinity. -/
def primesOf (N : ℕ) : Support :=
  N.primeFactors.attach.image fun p => rational ⟨p.val,Nat.prime_of_mem_primeFactors p.prop⟩

lemma primesOf_eq (N : ℕ) : rationalSupport (primesOf N) = N.primeFactors := by
  rw [primesOf,rationalSupport,Finset.image_image]
  ext p
  simp [Function.comp_def]

lemma mem_primesOf {N : ℕ} (h : 0 < N) (p : PrimePlace ℚ) :
    p ∈ primesOf N ↔ residualPrime p ∣ N := by
  have e : residualPrime p ∈ rationalSupport (primesOf N) ↔ p ∈ primesOf N :=
    by
      rw [rationalSupport,Finset.mem_image]
      exact ⟨fun ⟨_,hv,he⟩ => residual_inj he ▸ hv,fun h' => ⟨_,h',rfl⟩⟩
  rw [← e,primesOf_eq,Nat.mem_primeFactors]
  simp [residualPrime_prime p,h.ne']

/-- Harbater's Conjecture 2.1, with an absolute additive constant. -/
theorem conjecture_2_1 :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → Squarefree N →
    ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
    ∀ f : Gtame ℚ (primesOf N) →* H, Continuous f → Function.Surjective f →
      (Group.rank H : ℝ) ≤ log N + C := by
  obtain ⟨C,h⟩ := finite_quotients
  refine ⟨C,fun N _ hN H _ _ _ _ f hc hs => ?_⟩
  have g := h (primesOf N) H f hc hs
  rwa [supportProduct,primesOf_eq,Nat.prod_primeFactors_of_squarefree hN] at g

#print axioms mem_primesOf
#print axioms conjecture_2_1

end Harbater
