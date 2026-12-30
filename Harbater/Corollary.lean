module
public import Harbater.AllPrimes
public import Harbater.Squarefree

@[expose] public noncomputable section
namespace Harbater.Article
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Tame NumberField Real

/-- All finite primes dividing N, together with all primes at infinity. -/
def support (N : ℕ) : Finset (Prime ℚ) :=
  (primesOf N).disjSum {default}

lemma support_left (N : ℕ) : (support N).toLeft = primesOf N := by
  unfold support
  exact Finset.toLeft_disjSum

lemma support_finite {N : ℕ} (h : 0 < N) (p : PrimePlace ℚ) :
    Sum.inl p ∈ support N ↔ residualPrime p ∣ N := by
  simp only [support, Finset.inl_mem_disjSum, mem_primesOf h]

lemma support_infinite (N : ℕ) (w : InfinitePlace ℚ) :
    Sum.inr w ∈ support N := by
  simp only [support,Finset.inr_mem_disjSum,Finset.mem_singleton]
  exact Subsingleton.elim _ _

/-- Conjecture 2.1, using the same convention for S as in Theorems A and B. -/
theorem conjecture_2_1 :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → Squarefree N →
    ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
    ∀ f : group ℚ (support N) →* H, Continuous f → Function.Surjective f →
      (Group.rank H : ℝ) ≤ log N + C := by
  obtain ⟨C,h⟩ := Harbater.conjecture_2_1
  refine ⟨C,fun N hN hsq => ?_⟩
  have at_support (S : Support) (e : S = primesOf N) :
      ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
      ∀ f : Gtame ℚ S →* H, Continuous f → Function.Surjective f →
        (Group.rank H : ℝ) ≤ log N + C := by
    subst S
    exact h N hN hsq
  exact at_support _ (support_left N)

#print axioms support_finite
#print axioms support_infinite
#print axioms conjecture_2_1

end Harbater.Article
