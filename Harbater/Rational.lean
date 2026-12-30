module
public import Harbater.Allocate
public import Harbater.Reduction

@[expose] public noncomputable section
namespace Harbater
open Tame Real NumberField
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Window

theorem uniform_labels : ∃ B : ℝ, 0 ≤ B ∧ LabelBound B := by
  obtain ⟨A,hA,ha⟩ := plain_margin
  refine ⟨multiplier A,multiplier_nn hA,?_⟩
  intro n hn S E adm G C _ _ _ _ _ z
  exact realized hA ha hn (setup_at hn (funded_Q adm n)) (fun _ _ _ _ => grows hn (funded_Q adm n))
    (sufficient_allot hn S E) z

theorem rational_order :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Support, TestGeneration S (C * target (size S)) := by
  obtain ⟨B,hb,hl⟩ := uniform_labels
  have hc := costConstant_nonneg hb
  exact ⟨_,by positivity,from_labels hb hl⟩

theorem small_coefficient {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Support, TestGeneration S (ε * size S + C) := by
  obtain ⟨B,hb,hl⟩ := uniform_labels
  have hc := costConstant_nonneg hb
  exact ⟨_,by positivity,epsilon_from_labels hb hl he⟩

theorem harbater :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Support, TestGeneration S (size S + C) := by
  simpa only [one_mul] using small_coefficient (ε := 1) zero_lt_one

theorem finite_quotients :
    ∃ C : ℝ, ∀ S : Finset (PrimePlace ℚ),
    ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
    ∀ f : Gtame ℚ S →* H, Continuous f → Function.Surjective f →
       (Group.rank H : ℝ) ≤ log (supportProduct S) + C := by
  obtain ⟨C,_,h⟩ := harbater
  exact ⟨C,fun S => (h S).2⟩

#print axioms uniform_labels
#print axioms rational_order
#print axioms small_coefficient
#print axioms harbater
#print axioms finite_quotients

end Harbater
