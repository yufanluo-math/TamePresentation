module
public import Harbater.Allocate

@[expose] public noncomputable section
namespace Harbater.Window
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open BSD BSD.SharedCat BSD.P2
open scoped Classical Cut ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts

open Log P3 P3.CoeffMod Realization Box Rect Subobject
open Probe Probe.Stone PairSheet
variable {R : Realization} {k : Bool ↪ ℝ} {m : ℕ} [NeZero m]
  {D : Pole × Pole} {U : R.sat.C}
open Tame
variable [R.World] {E : Level} {i j : Bool} {n : ℕ}
variable {S : Support} {V : Cut Pole} {b c d : Paint E} {p t : Cut ℝ}


open Real
/-- A direct form of the uniform estimate. The constant is chosen before
the level, representation, ambient probe, coefficient size and labels. -/
theorem total_cost :
    ∃ A : ℕ → ℝ, (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ A n ∧ A n ≤ C * exp n) ∧
      ∀ {R : Realization} [R.World] {k : Bool ↪ ℝ} {m : ℕ} [NeZero m]
        {U : R.sat.C} {n : ℕ} (hn : 0 < n)
        {E : Level} {S : Support} (_ : Funded E S n) {i j : Bool}, i ≠ j →
        ∀ (xs : E.G → R.B.up.L U (cyc m)), R.b = 1 → 1 < m →
          (∀ g, fits k refBox (xs g)) → Ready k i (well S hn) xs →
          Probe.cost (P := R.sat) (fun a => Current k i j n 1 (along xs a)) ≤
            ENNReal.ofReal (testLog m * A n * (A n + 1)) := by
  obtain ⟨a,ha,room⟩ := plain_margin
  refine ⟨fun n => (a+1)*exp n,⟨a+1,by linarith,?_⟩,?_⟩
  · intro n
    exact ⟨one_le_mul_of_one_le_of_one_le (by linarith) (one_le_exp_iff.mpr (by positivity)),le_rfl⟩
  intro R _ k m _ U n hn E S adm i j ne xs hb hm hx hy
  refine (uniform_step hb hm (setup_at hn adm i j ne) ha room hn hx hy).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h := testLog_pos m
  rw [two_mul,exp_add]
  have a' : 0 < a := by linarith
  have diff : 0 ≤ testLog m * (a+1) * exp n * (exp n + 1) := by positivity
  linarith

#print axioms total_cost

end Harbater.Window
