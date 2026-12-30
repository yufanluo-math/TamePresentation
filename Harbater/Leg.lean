module
public import Harbater.Rise
public import Harbater.LocalSplit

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

open Log P3 P3.CoeffMod Realization Box Rect Subobject
open Probe Probe.Stone PairSheet
variable {R : Realization} {k : Bool ↪ ℝ} {m : ℕ} [NeZero m]
  {D : Pole × Pole} {U : R.sat.C}
open Tame
variable [R.World] {E : Level} {i j : Bool} {n : ℕ}
variable {S : Support} {V : Cut Pole} {b c d : Paint E} {p t : Cut ℝ}

def refBox : Pole × Pole := (Pole.H,Pole.H)

lemma ref_pic : picture refBox = unitBox := by
  apply congrArg (Twist.rectangle (S := Seam))
  funext l; cases l <;> rfl

def leg (i : Bool) : Cut Pole →+ Pole × Pole where
  toFun a := if i then (0,a.val) else (a.val,0)
  map_zero' := by cases i <;> rfl
  map_add' a b := by cases i <;> ext1 <;> simp

lemma leg_nn (i : Bool) (A : Cut Pole) : 0 ≤ leg i A := by
  cases i
  exact ⟨A.prop,le_rfl⟩
  exact ⟨le_rfl,A.prop⟩

lemma leg_le (D : Pole × Pole) (i : Bool) (A : Cut Pole) : D ≤ D + leg i A :=
  le_add_of_nonneg_right (leg_nn ..)

lemma pic_add (D D' : Pole × Pole) : picture (D + D') = picture D + picture D' := by
  unfold picture
  rw [← Twist.rectangle_add]
  exact congrArg Twist.rectangle (by funext l; cases l <;> rfl)

lemma pic_leg (i : Bool) (V : Cut Pole) : picture (leg i V) = (mark i V).val := by
  cases i
  · exact congrArg Subtype.val (duoL V)
  · exact congrArg Subtype.val (duoR V)

lemma pic_rise (D : Pole × Pole) (i : Bool) (V : Cut Pole) :
    picture D + (mark i V).val = picture (D + leg i V) := by rw [pic_add,pic_leg]

lemma focus_leg (v : Cut Board) :
    push ((R.pairSheet k m).incl (leg_le D i V)) (focus R k m D v) =
      focus R k m (D + leg i V) (v + mark i V) :=
  focus_up _ (pic_rise ..) _

lemma focus_zero :
    focus R k m D 0 = ⊤ := by rw [focus,Slot.inc_zero,OrderIso.map_top]

lemma focus_guard
    (h : FrameRule (paint i j n c) (paint i j n d) (bar i V t))
    (hw : (picture D - (paint i j n (c+d+b)).val).Wide) :
    focus R k m D (paint i j n b + bar i V t) ≤
      focus R k m D (paint i j n (c+b)) ⊔ focus R k m D (paint i j n (d+b)) := by
  have w : (picture D - (paint i j n b).val - (paint i j n c).val -
      (paint i j n d).val).Wide := by
    rw [map_add,map_add] at hw
    convert hw using 1
    change _ = picture D - ((paint i j n c).val + (paint i j n d).val + (paint i j n b).val)
    abel
  have f := film_good R k m
  have a := Slot.inc_guard (f.guard h) (paint i j n b) (picture D)
    (pos_vanish f w (by decide : (0:ℤ) < 1))
  unfold focus
  rw [← (view R k m D).map_sup,add_comm (paint i j n b),map_add (paint i j n),map_add (paint i j n)]
  exact (view R k m D).monotone a

#print axioms focus_guard

end Harbater.Window
