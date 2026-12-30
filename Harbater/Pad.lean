module
public import Harbater.Atoms
public import Harbater.Finish
public import Harbater.Margins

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

def ballast (a : Bool) (x : Cut ℝ) : Cut Pole :=
  bars (if a then atRat ⟨2,Nat.prime_two⟩ else ⟨Pole.H,Pole.H_nonneg⟩) x

lemma ballast_width (a : Bool) (x : Cut ℝ) : (ballast a x).val.width = x.val := by
  cases a <;> simp [ballast,bars,atRat]

lemma ballast_apart (x : Cut ℝ) : apart (ballast false x).val (ballast true x).val := by
  let F : Level := Classical.ofNonempty
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  change apart (x.val • Pole.H) (x.val • Pole.atBase (.finite (ratPlace p)))
  apply pin_apart (Pole.isPin_H.smul _) ((Pole.atLevel_H F).smul _)
    ((Pole.atLevel_atBase _ _).smul _)
  intro w
  rw [Pole.down_smul,Pole.down_smul,Pole.H,Pole.down_atBase,Pole.down_atBase]
  cases w.below ℚ <;> simp

def pads (a b : Bool) (x : Cut ℝ) :=
  mark false (ballast a x) + mark true (ballast b x)

def padBox (a b : Bool) (x : Cut ℝ) :=
  refBox + (leg false (ballast a x) + leg true (ballast b x))

lemma pad_eq (a b : Bool) (x : Cut ℝ) :
    picture refBox + (pads a b x).val = picture (padBox a b x) := by
  rw [padBox,pic_add,pic_add,pic_leg,pic_leg]; rfl

lemma pad_le (a b : Bool) (x : Cut ℝ) : refBox ≤ padBox a b x :=
  le_add_of_nonneg_right (add_nonneg (leg_nn ..) (leg_nn ..))

lemma kill_pads {C : Type*} [Category* C] [Abelian C] {A : ChDiagram Board C}
    (f : Good A) {p q : Cut Board} (hn : SlotNonneg A [p,q])
    {d : Board} {z : Subobject ((Slot.corner A p q).obj d)} {u : Cut Board}
    (x : Cut ℝ)
    (h : ∀ a b, Slot.Killed (H := Slot.corner A p q) z (u + pads a b x)) :
    Slot.Killed (H := Slot.corner A p q) z u := by
  have sq (i : Bool) : CartSq (Slot.corner A p q) (mark i (ballast false x))
      (mark i (ballast true x)) :=
    Slot.crt_cart (f.cr i (p := ballast false x) (q := ballast true x) (ballast_apart x)) hn
  have t (a : Bool) :
      Slot.Killed (H := Slot.corner A p q) z (u + mark false (ballast a x)) := by
    apply Slot.Killed.meet (sq true)
    · rw [add_assoc]; exact h a false
    · rw [add_assoc]; exact h a true
  exact Slot.Killed.meet (sq false) (t false) (t true)

lemma pad_width (a b : Bool) (x : Cut ℝ) (l : Bool) :
    (picture (padBox a b x)).width l = 1+x.val := by
  rw [← pad_eq,ref_pic]
  change (unitBox + (Twist.unary false (ballast a x).val +
    Twist.unary true (ballast b x).val)).width l = _
  cases l <;> simp [unitBox,ballast_width]

#print axioms kill_pads

end Harbater.Window
