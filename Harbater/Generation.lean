module
public import Harbater.Chebyshev
public import Harbater.LowerLayer
public import Harbater.Orders
public import Harbater.Squarefree

@[expose] public noncomputable section
namespace Harbater
open Tame Real NumberField
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Filter Module

variable (K : Type*) [Field K] [NumberField K]

/-- Cardinality of a smallest generating tuple of the tame Krull group. -/
def generatorNumber (S : Finset (PrimePlace K)) : ℕ := Nat.find (finite_generation K S)

lemma generatorNumber_spec (S : Finset (PrimePlace K)) :
    GeneratedBy (Gtame K S) (generatorNumber K S) := Nat.find_spec (finite_generation K S)

lemma generatorNumber_min (S : Finset (PrimePlace K)) {d : ℕ} (h : GeneratedBy (Gtame K S) d) :
    generatorNumber K S ≤ d := Nat.find_min' (finite_generation K S) h

def logSupport (S : Finset (PrimePlace K)) := log (supportProduct S)

theorem generation_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset (PrimePlace K),
    (generatorNumber K S : ℝ) ≤ C * (1 + logSupport K S / log (2 + logSupport K S)) := by
  obtain ⟨C,hC,h⟩ := upper_generated K
  refine ⟨C,hC,fun S => ?_⟩
  have ht := target_ge (log_natCast_nonneg (supportProduct S))
  exact (Nat.cast_le.mpr (generatorNumber_min K S (h S))).trans
    (Nat.floor_le (mul_nonneg hC (zero_le_one.trans ht)))

lemma logSupport_eq (n : ℕ) : logSupport K (overSupport K (firstOdd n)) = weight n := by
  rw [logSupport,log_supportProduct,support_exact K (firstOdd_ok n)]
  rfl

theorem generation_lower :
    ∃ S : ℕ → Finset (PrimePlace K), Tendsto (fun n => logSupport K (S n)) atTop atTop ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1-ε)*logSupport K (S n) / log (logSupport K (S n)) ≤ generatorNumber K (S n) := by
  refine ⟨fun n => overSupport K (firstOdd n),?_,?_⟩
  · simpa only [logSupport_eq] using weight_large
  intro ε he
  filter_upwards [asymptotic_bound (finrank ℚ K) ε (Nat.cast_nonneg _) he] with n hn
  simp only [logSupport_eq]
  apply hn _ (Nat.cast_nonneg _)
  exact_mod_cast lower_additive (firstOdd_ok n) (generatorNumber_spec K _)

/-- Theorem A. Both estimates concern the same minimum on the full Krull group. -/
theorem theorem_A :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset (PrimePlace K),
      (generatorNumber K S : ℝ) ≤ C * (1 + logSupport K S / log (2 + logSupport K S))) ∧
    (∃ S : ℕ → Finset (PrimePlace K), Tendsto (fun n => logSupport K (S n)) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (1-ε)*logSupport K (S n) / log (logSupport K (S n)) ≤ generatorNumber K (S n)) :=
  ⟨generation_upper K,generation_lower K⟩

#print axioms generatorNumber_spec
#print axioms generatorNumber_min
#print axioms generation_upper
#print axioms generation_lower
#print axioms theorem_A
#print axioms conjecture_2_1

end Harbater
