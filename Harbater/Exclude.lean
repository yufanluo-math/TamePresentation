module
public import Harbater.SlotObstruction

@[expose] public noncomputable section
namespace Harbater.Slot
open OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open BSD BSD.SharedCat BSD.P2
open scoped Classical Cut ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts
open Subobject FM
variable {C T : Type*} [Category* C] [Abelian C]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {R : ChDiagram T C} {H : T ⥤ C} {d e : T} {p q b v : Cut T} {ps : List (Cut T)}
variable {w u : Cut T} {X : Subobject (H.obj d)}

variable {ι : Type*} [DecidableEq ι]

/-- Eliminate increases sharing no summand. This also covers an empty support
provided that one knows the class dies after the whole sum. -/
lemma Killed.remove_sum (P : ι → Cut T) (s : Finset ι)
    (cart : ∀ i a, i ∉ a → CartSq H (P i) (∑ j ∈ a, P j))
    (all : Killed (H := H) X (w + ∑ j ∈ s, P j))
    (skip : ∀ i ∈ s, Killed (H := H) X (w + ∑ j ∈ s.erase i, P j)) :
    Killed (H := H) X w := by
  induction s using Finset.induction_on generalizing w with
  | empty => simpa using all
  | @insert i s hi ih =>
    refine Killed.meet (cart i s hi) ?_ ?_
    · apply ih
      · rw [Finset.sum_insert hi,← add_assoc] at all
        exact all
      intro j hj
      have e : i ≠ j := by rintro rfl; exact hi hj
      have h := skip j (Finset.mem_insert_of_mem hj)
      rw [Finset.erase_insert_of_ne e,Finset.sum_insert
        (show i ∉ s.erase j from fun hx => hi (Finset.mem_of_mem_erase hx)),← add_assoc] at h
      exact h
    · simpa only [Finset.erase_insert hi] using skip i (Finset.mem_insert_self ..)

lemma Killed.remove_all (P : ι → Cut T) (s : Finset ι)
    (cart : ∀ i a, i ∉ a → CartSq H (P i) (∑ j ∈ a, P j)) (ne : s.Nonempty)
    (skip : ∀ i ∈ s, Killed (H := H) X (w + ∑ j ∈ s.erase i, P j)) :
    Killed (H := H) X w := by
  apply Killed.remove_sum P s cart _ skip
  obtain ⟨i,hi⟩ := ne
  apply (skip i hi).weaken
  conv_rhs => rw [← Finset.add_sum_erase s P hi]
  exact add_le_add_right (le_add_of_nonneg_left bot_le) _

#print axioms Killed.remove_all

end Harbater.Slot
