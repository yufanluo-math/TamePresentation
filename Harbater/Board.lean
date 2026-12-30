module
public import Harbater.GuardPole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch

@[expose] public noncomputable section
namespace Harbater.Window
open Tame Real
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.SharedCat BSD.P2
open scoped Classical Cut
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

variable {E : Level} {n : ℕ} {S : Support} {i j : Bool}

abbrev Board := Twist Bool Pole Seam
abbrev Paint (E : Level) := Cut (E.G → ℝ)

def mark (i : Bool) : Cut Pole →+ Cut Board where
  toFun x := unaryCut i x
  map_zero' := Subtype.ext (Twist.unary_zero _)
  map_add' _ _ := Subtype.ext (Twist.unary_add ..)

def tint (n : ℕ) (d : Paint E) : Cut Seam :=
  ⟨ink E n d.val,ink_nn E n _ d.prop⟩

def paint (i j : Bool) (n : ℕ) : Paint E →+ Cut Board where
  toFun d := seamCut i j (tint n d)
  map_zero' := by
    apply Subtype.ext
    change Twist.pair i j (ink E n 0) = 0
    rw [map_zero, Twist.pair_zero]
  map_add' a b := by
    apply Subtype.ext
    change Twist.pair i j (ink E n (a.val+b.val)) =
      Twist.pair i j (ink E n a.val) + Twist.pair i j (ink E n b.val)
    rw [map_add,Twist.pair_add]

def bars (V : Cut Pole) : Cut ℝ →+ Cut Pole where
  toFun a := ⟨a.val • V.val,smul_nonneg a.prop V.prop⟩
  map_zero' := Subtype.ext (zero_smul ..)
  map_add' _ _ := Subtype.ext (add_smul ..)

def bar (i : Bool) (V : Cut Pole) := (mark i).comp (bars V)

def point (w : Place E) : Cut Pole := ⟨(Cell.place E w).pole, by
  simpa [pt] using pt_nn w (show (0:ℝ) ≤ 1 from zero_le_one)⟩

def well (S : Support) (hn : 0 < n) : Cut Pole := ⟨fund S n,fund_nn S hn⟩

def except (S : Support) (hn : 0 < n) (w : Place E) : Cut Pole :=
  ⟨omitAt E (fund S n) w,omit_nn (fund_nn S hn) (fund_pin S n) (fund_level S n E) w⟩

variable {d e : Paint E} {r : Cut ℝ} {V : Cut Pole}

lemma paint_mono (h : d ≤ e) : paint i j n d ≤ paint i j n e :=
  Twist.pair_mono i j (ink_mono E n h)

lemma mark_mono {V W : Cut Pole} (h : V ≤ W) : mark i V ≤ mark i W :=
  Twist.unary_mono i h

lemma bar_mono (i : Bool) (V : Cut Pole) : Monotone (bar i V) := by
  intro x y h
  exact mark_mono (V := bars V x) (W := bars V y) (smul_le_smul_of_nonneg_right
    (show x.val ≤ y.val from h) V.prop)

lemma paint_one (hij : i ≠ j) (n : ℕ) (d : Paint E) : OneCut (paint i j n d) :=
  OneCut.seam hij _

lemma mark_one (i : Bool) (V : Cut Pole) : OneCut (mark i V) := OneCut.unary ..

lemma paint_left (hij : i ≠ j) (n : ℕ) (d : Paint E) (V : Cut Pole) :
    Contact (paint i j n d) (mark i V) := Contact.seam hij _ _

lemma paint_right (hij : i ≠ j) (n : ℕ) (d : Paint E) (V : Cut Pole) :
    Contact (paint i j n d) (mark j V) := by
  change Contact (seamCut i j (tint n d)) (unaryCut j V)
  rw [← seamCut_rev]
  exact .seam (Ne.symm hij) _ _

lemma ink_apart (n : ℕ) (h : Two d.val e.val) (o : Bool) (z : TimeAxis) :
    tile E n d.val o z = 0 ∨ tile E n e.val o z = 0 := by
  rw [tile_eval,tile_eval]
  rcases h (color E o (E.res z.g)) with u|u
  · exact .inl (by rw [u,zero_mul,mul_zero])
  · exact .inr (by rw [u,zero_mul,mul_zero])

lemma protect_left (hij : i ≠ j) (h : Two d.val e.val)
    (g : Guards (.ofSeam (tile E n d.val true)) (.ofSeam (tile E n e.val true)) V.val) :
    FrameRule (paint i j n d) (paint i j n e) (mark i V) := by
  change FrameRule (seamCut i j (tint n d)) (seamCut i j (tint n e)) (unaryCut i V)
  rw [← seamCut_rev j i (tint n d), ← seamCut_rev j i (tint n e)]
  exact .costEdges (Ne.symm hij) (ink_compact E n d.val).transpose
    (ink_compact E n e.val).transpose ((Seam.apart_def ..).mpr (ink_apart n h true))
    ((Seam.costEdges_pole ..).mpr g)

lemma protect_right (hij : i ≠ j) (h : Two d.val e.val)
    (g : Guards (.ofSeam (tile E n d.val false)) (.ofSeam (tile E n e.val false)) V.val) :
    FrameRule (paint i j n d) (paint i j n e) (mark j V) :=
  .costEdges hij (ink_compact E n d.val)
    (ink_compact E n e.val) ((Seam.apart_def ..).mpr (ink_apart n h false))
    ((Seam.costEdges_pole ..).mpr g)

lemma left_rule (hn : 0 < n) (adm : Funded E S n) (hij : i ≠ j)
    (h : Two d.val e.val) (hd : Below (d.val+e.val) r.val) :
    FrameRule (paint i j n d) (paint i j n e) (bar i (well S hn) r) := by
  apply protect_left hij h
  have g := (guard hn adm h d.prop e.prop r.prop hd true).guards
  simp only [gain,ite_true,mul_one] at g
  exact g

lemma omitted_rule (hn : 0 < n) (adm : Funded E S n) (hij : i ≠ j)
    (h : Two d.val e.val) (hd : Below (d.val+e.val) r.val)
    {w : Place E} (hs : Separate d.val e.val w) :
    FrameRule (paint i j n d) (paint i j n e) (bar i (except S hn w) r) :=
  protect_left hij h (guard_omit hn adm h d.prop e.prop r.prop hd hs).guards

#print axioms left_rule
#print axioms omitted_rule

end Harbater.Window
