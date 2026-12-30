module
public import Harbater.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairSheet.Matches.TransferProof

@[expose] public noncomputable section
namespace Harbater.Window
open OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open BSD BSD.SharedCat BSD.P2
open scoped Classical Cut ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts

open PairSheet

/-- One nonempty family of nonnegative finite expressions works at
every level.  Each expression has at most one cap on a branch. -/
theorem expressions {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    {W : PairSheet C} {r : ℝ} (hl : W.HasLengths r) {P : Rx} (h : 0 ≤ P) :
    ∃ T : Set Reading, T.Nonempty ∧
      (∀ e ∈ T, ∀ f ∈ T, Reading.inf e f ∈ T) ∧
      (∀ e ∈ T, e.depth ≤ 1 ∧ ∀ D, 0 ≤ W.scoreRead D e) ∧
      ∀ (D : Pole × Pole) (s : ℝ), 0 < s → s ≤ 1 →
        W.kernel D (s • P) = ⨅ e : T, (W.scoreRead D e.val).level s := by
  refine ⟨{e | Matches.Safe P e},?_,?_,?_,?_⟩
  · let g : Generator := .left (.time ⟨Classical.ofNonempty,1,0,1,zero_lt_one⟩) 0
    exact ⟨.atom g,Matches.Safe.atom g (by simp [g]; exact h.2)⟩
  · exact fun _ he _ hf => Matches.Safe.inf he hf
  · intro e he
    refine ⟨Matches.Safe.depth he,fun D => ?_⟩
    rw [Score.zero_eq]
    intro s
    by_cases hs : s ≤ 0
    · rw [Score.level_const,_root_.ite_eq_left hs]
      exact (Matches.value_top e hs).ge
    · rw [Score.level_const,_root_.ite_eq_right hs]
      exact bot_le
  · intro D s hs hs'
    exact Matches.representation hl h hs hs'

#print axioms expressions

end Harbater.Window
