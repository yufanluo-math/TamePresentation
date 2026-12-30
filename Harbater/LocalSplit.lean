module
public import Harbater.Scale
public import Harbater.Palette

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

lemma film_good (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m] :
    Good (film R k m) := R.studio_frame _ _

lemma contact_mark (hij : i ≠ j) (n : ℕ) (c : Paint E) (V : Cut Pole) :
    CartSq (H0 (film R k m)) (paint i j n c) (mark i V) :=
  SlotNonneg.cartSq_clean ((film_good R k m).single (paint_one hij n c)).ge
    ((film_good R k m).contact (paint_left hij n c V)).ge

lemma focus_pin (hij : i ≠ j) (n : ℕ) (c : Paint E) (v : Cut Pole) :
    focus R k m D (paint i j n c) ⊓ focus R k m D (mark i v) =
    focus R k m D (paint i j n c + mark i v) := by
  unfold focus
  rw [← (view R k m D).map_inf,Slot.inc_meet (contact_mark hij n c v)]

lemma focus_meet (hij : i ≠ j)
    (h : FrameRule (paint i j n c) (paint i j n d) (bar i V t)) (b : Paint E) :
    focus R k m D (paint i j n (c+b)) ⊓ focus R k m D (paint i j n (d+b)) =
    focus R k m D (paint i j n (c+d+b)) := by
  have f := film_good R k m
  have : Mono ((H0 (film R k m)).map (backStep (picture D) (paint i j n b))) := f.mono_H0 _
  have sq := SlotNonneg.cartSq_clean (f.single (paint_one hij n c)).ge (f.pair h).ge
  unfold focus
  simp only [map_add,← (view R k m D).map_inf,Slot.inc_shared sq]

/-- Uniform room is needed only for bounded increments at the same level. -/
def Room (D : Pole × Pole) (i j : Bool) (E : Level) (n : ℕ) (V : Cut Pole) : Prop :=
  ∀ a : Paint E, Below a.val 1 → ∀ u : Cut ℝ, u.val ≤ 12 →
    (picture D - (bar i V u).val - (paint i j n a).val).Wide

lemma focus_split (hij : i ≠ j) (room : Room D i j E n V)
    (h : FrameRule (paint i j n c) (paint i j n d) (bar i V t))
    (h1 : Below (c+d+b).val 1) (hp : p.val ≤ 12) :
    focus R k m D (paint i j n b) ⊓ focus R k m D (bar i V (p+t)) ≤
      focus R k m D (paint i j n (c+b)) ⊔
      (focus R k m D (paint i j n (d+b)) ⊓ focus R k m D (bar i V p)) := by
  let B := paint i j n b + bar i V p
  have w : (picture D - B.val - (paint i j n c).val - (paint i j n d).val).Wide := by
    have u := room _ h1 p hp
    rw [map_add,map_add] at u
    change (picture D - ((paint i j n b).val + (bar i V p).val) - _ - _).Wide
    convert u using 1
    change _ = picture D - _ - ((paint i j n c).val + (paint i j n d).val + (paint i j n b).val)
    abel
  have f := film_good R k m
  have a := Slot.inc_guard (f.guard h) B (picture D) (pos_vanish f w (by decide : (0:ℤ) < 1))
  have emp (v : Cut ℝ) (e : Paint E) :
      focus R k m D (paint i j n e) ⊓ focus R k m D (bar i V v) =
        focus R k m D (paint i j n e + bar i V v) := focus_pin hij n e (bars V v)
  rw [emp,emp,map_add (bar i V),
    show paint i j n b + (bar i V p + bar i V t) = bar i V t + B by unfold B; ac_rfl,
    map_add (paint i j n),map_add (paint i j n),add_assoc (paint i j n d)]
  refine le_trans ((view R k m D).monotone a) ?_
  rw [(view R k m D).map_sup]
  apply sup_le_sup _ le_rfl
  exact focus_anti (by unfold B; rw [← add_assoc]; exact le_add_of_nonneg_right bot_le)

#print axioms focus_meet
#print axioms focus_split

end Harbater.Window
