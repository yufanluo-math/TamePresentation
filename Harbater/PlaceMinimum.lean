module
public import Harbater.PointRestriction
public import Harbater.Concentration
public import Harbater.Kill

@[expose] public noncomputable section
namespace Harbater.Window
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Tame Real
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.SharedCat BSD.P2
open scoped Classical Cut
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

variable {E : Level} {n : ℕ} {S : Support} {i j : Bool}

open _root_.CategoryTheory CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
variable {D : Type*} [Category* D] [Abelian D] {R : ChDiagram Board D}


open Subobject
attribute [local instance 2000] Preorder.smallCategory
variable {p q : Cut Board} {d : Board} {u v : Cut Pole}

lemma joint_mark (f : Good R) (hn : SlotNonneg R [p,q])
    (hd : u.val ⊓ v.val = 0) (i : Bool) :
    CartSq (Slot.corner R p q) (mark i u) (mark i v) := by
  apply Slot.crt_cart _ hn
  apply f.cr
  exact (Pole.apart_iff u.prop v.prop).mpr hd

theorem localize (f : Good R) (hn : SlotNonneg R [p,q])
    (hd : u.val ⊓ v.val = 0) (i : Bool) (d : Board) :
    Mono (biprod.lift ((Slot.corner R p q).map (stepR d (mark i u)))
      ((Slot.corner R p q).map (stepR d (mark i v)))) := by
  constructor
  intro X a b e
  apply (joint_mark f hn hd i d).hom_ext
  · simpa using congrArg (· ≫ biprod.fst) e
  · simpa using congrArg (· ≫ biprod.snd) e

def jointMin (u v : Cut Pole) : Cut Pole := ⟨u.val ⊓ v.val,le_inf u.prop v.prop⟩
variable {X : Subobject ((Slot.corner R p q).obj d)}

lemma killed_min (f : Good R) (hn : SlotNonneg R [p,q])
    (hu : Slot.Killed (H:=Slot.corner R p q) X (mark i u))
    (hv : Slot.Killed (H:=Slot.corner R p q) X (mark i v)) :
    Slot.Killed (H:=Slot.corner R p q) X (mark i (jointMin u v)) := by
  have a : jointMin u v ≤ u := show u.val ⊓ v.val ≤ u.val from _root_.inf_le_left
  have b : jointMin u v ≤ v := show u.val ⊓ v.val ≤ v.val from _root_.inf_le_right
  have e : (Cut.diff a).val ⊓ (Cut.diff b).val = 0 := by
    ext z
    simp only [Cut.coe_diff,jointMin,Pole.inf_apply,Pole.sub_apply,Pole.zero_apply]
    rcases le_total (u.val z) (v.val z) with h|h
    · rw [inf_eq_left.mpr h,sub_self,inf_eq_left.mpr (sub_nonneg.mpr h)]
    · rw [inf_eq_right.mpr h,sub_self,inf_eq_right.mpr (sub_nonneg.mpr h)]
  apply Slot.Killed.meet (joint_mark f hn e i)
  · rw [← map_add,Cut.add_diff]; exact hu
  · rw [← map_add,Cut.add_diff]; exact hv

variable {I : Type*} {s : Finset I} (P : I → Cut Pole)

def minMark (hs : s.Nonempty) : Cut Pole :=
  ⟨s.inf' hs (fun a => (P a).val),Finset.le_inf' _ _ fun a _ => (P a).prop⟩

theorem killed_minimum (f : Good R) (hn : SlotNonneg R [p,q]) (hs : s.Nonempty)
    (h : ∀ a ∈ s, Slot.Killed (H:=Slot.corner R p q) X (mark i (P a))) :
    Slot.Killed (H:=Slot.corner R p q) X (mark i (minMark P hs)) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    have hx := h a (Finset.mem_insert_self ..)
    rcases s.eq_empty_or_nonempty with rfl|ht
    · exact hx
    have e : minMark P hs = jointMin (P a) (minMark P ht) := by
      apply Subtype.ext
      exact Finset.inf'_insert ht _
    rw [e]
    exact killed_min f hn hx (ih ht (fun b hb => h b (Finset.mem_insert_of_mem hb)))

#print axioms localize
#print axioms killed_minimum

end Harbater.Window
