module
public import Harbater.Interaction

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
variable {s : Finset E.G} {r : Cut ℝ} {f g : s → ℚ} {a : ℚ}
variable {δ : ℚ} {D' : Pole × Pole}
variable {xs : E.G → R.B.up.L U (cyc m)} {W : Place E → Cut Pole}

open Real

/-- The final pricing rectangle only widens by the margin for the whole band. -/
def workBox (i : Bool) (V : Cut Pole) (t x : Cut ℝ) :=
  picture (padBox false false x) + (bar i V t).val

lemma work_eq (i : Bool) (V : Cut Pole) (t x : Cut ℝ) :
    workBox i V t x = picture (nextBox refBox i V t) + (pads false false x).val := by
  rw [workBox,← pad_eq,← next_eq]; abel

lemma work_edge (i j l : Bool) (V : Cut Pole) (t x : Cut ℝ) :
    (workBox i V t x).seam j l = 0 := by simp [workBox,bar_seam,picture]

lemma work_width (i l : Bool) (V : Cut Pole) (t x : Cut ℝ) :
    (workBox i V t x).width l = 1 + x.val + if l = i then t.val * V.val.width else 0 := by
  rw [workBox,Twist.width_add,Pi.add_apply,pad_width,bar_width]

lemma work_room (i j : Bool) (V : Cut Pole) (t x : Cut ℝ) :
    isRoom (workBox i V t x) i j (1 + x.val) := by
  have h (l) : 1+x.val ≤ (workBox i V t x).width l := by
    rw [work_width]
    apply le_add_of_nonneg_right
    split <;> [exact mul_nonneg t.prop (Pole.width_nonneg V.prop);exact le_rfl]
  exact ⟨work_edge ..,h i,h j⟩

lemma work_reach {A : ℝ} (hA : 1 ≤ A) (i j : Bool) (V : Cut Pole) (t : Cut ℝ) (n : ℕ) :
    isRoom (workBox i V t (clipR (A * exp n - 1))) i j (A * exp n) := by
  have a := work_room i j V t (clipR (A * exp n - 1))
  have l : 1 ≤ A * exp n := one_le_mul_of_one_le_of_one_le hA (one_le_exp_iff.mpr (by positivity))
  rw [clipR_val (sub_nonneg.mpr l),add_sub_cancel] at a
  exact a

lemma work_area (i : Bool) (V : Cut Pole) (t x : Cut ℝ) :
    area (workBox i V t x) = (1+x.val) * (1+x.val+t.val * V.val.width) := by
  unfold area
  rw [work_width,work_width,work_edge]
  cases i <;> simp; ring

lemma work_max (hb : R.b = 1) (hm : 1 < m)
    {A : ℝ} (hA : 1 ≤ A) (n : ℕ) (i : Bool) (ht : t.val * V.val.width ≤ 1) :
    mass0 R k m (workBox i V t (clipR (A*exp n - 1))) ≤
      A * (A+1) * exp (2*(n:ℝ)) * testLog m := by
  let x := clipR (A * exp n - 1)
  have hw : (workBox i V t x).Wide := by
    rw [workBox,show (bar i V t).val = picture (leg i (bars V t)) from (pic_leg ..).symm,
      ← pic_add,picture,Twist.wide_rectangle]
    intro l
    have a := work_width i l V t x
    rw [workBox,show (bar i V t).val = picture (leg i (bars V t)) from (pic_leg ..).symm,
      ← pic_add,picture,Twist.width_rectangle,Pole.mass_eq_width] at a
    rw [Pole.mass_eq_width,a]
    have hp := x.prop
    have hu := mul_nonneg t.prop (Pole.width_nonneg V.prop)
    split <;> linarith
  have he := one_le_exp_iff.mpr (Nat.cast_nonneg (α := ℝ) n)
  have hl : 1 ≤ A*exp n := one_le_mul_of_one_le_of_one_le hA he
  rw [mass_euler R k m _ hw,stat,balance R k m hb hm,work_area,
    clipR_val (sub_nonneg.mpr hl),add_sub_cancel,two_mul,Real.exp_add]
  have hc := mul_le_mul_of_nonneg_left (ht.trans he) (zero_le_one.trans hl)
  nlinarith [mul_le_mul_of_nonneg_left hc (testLog_pos m).le]

#print axioms work_max

lemma branch_pad (hij : i ≠ j) (n : ℕ) (c : Paint E) (d : Board) (l : Bool) (a : Cut Pole) :
    elen ((Slot.branch (film R k m) (paint i j n c)).obj d) ≤
      elen ((Slot.branch (film R k m) (paint i j n c)).obj (d+(mark l a).val)) := by
  have ct : Contact (paint i j n c) (mark l a) := by
    have : l = i ∨ l = j := by cases l <;> cases i <;> cases j <;> simp_all
    rcases this with rfl|rfl
    · exact paint_left hij n c a
    · exact paint_right hij n c a
  have f := film_good R k m
  have mo : Mono ((Slot.branch (film R k m) (paint i j n c)).map (stepR d (mark l a))) :=
    (SlotNonneg.perm (f.contact ct).ge (.swap ..)).cutMono_cons.at' rfl _
  exact elen_le_of_mono ((Slot.branch (film R k m) (paint i j n c)).map (stepR d (mark l a)))

lemma work_increase (hij : i ≠ j) (n : ℕ) (g : E.G) (t x : Cut ℝ) (b : Board) :
    elen ((Slot.branch (film R k m) (strip i j n g t)).obj
      (picture (nextBox refBox i V t) - b)) ≤
    elen ((Slot.branch (film R k m) (strip i j n g t)).obj (workBox i V t x - b)) := by
  rw [work_eq,add_sub_right_comm]
  change _ ≤ elen ((Slot.branch (film R k m) (paint i j n (fleck g t))).obj
    (_ + ((mark false (ballast false x)).val + (mark true (ballast false x)).val)))
  rw [← add_assoc]
  exact (branch_pad hij n (fleck g t) _ false _).trans (branch_pad hij n _ _ true _)

#print axioms work_increase

end Harbater.Window
