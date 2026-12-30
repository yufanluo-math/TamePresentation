module
public import Harbater.Pad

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

lemma pic_mono {D D' : Pole × Pole} (h : D ≤ D') : picture D ≤ picture D' :=
  ⟨pairBox_mono h,le_rfl⟩

lemma bar_width (i : Bool) (V : Cut Pole) (x : Cut ℝ) (l : Bool) :
    (bar i V x).val.width l = if l = i then x.val * V.val.width else 0 := by
  change (Twist.unary (S := Seam) i (x.val • V.val)).width l = _
  rw [Twist.width_unary]
  simp

lemma bar_seam (i : Bool) (V : Cut Pole) (x : Cut ℝ) :
    (bar i V x).val.seam = 0 := rfl

lemma Room.sufficient (r : Room D i j E n V) : Spacious D i j E n := by
  intro c hc
  simpa using r c hc 0 (by norm_num)

lemma ample (hij : i ≠ j) (E : Level) (n : ℕ) (V : Cut Pole) :
    ∃ x : Cut ℝ, ∀ (a b : Bool) (D : Pole × Pole), padBox a b x ≤ D →
      Room D i j E n V := by
  obtain ⟨M,hM⟩ := color_margin E n
  let x := clipR (M + 12*V.val.width)
  refine ⟨x,?_⟩
  intro a b D hD c hc u hu
  apply hM _ hc i j hij
  have w (l : Bool) : M ≤ (picture D - (bar i V u).val).width l := by
    have wa := Twist.width_mono (pic_mono hD) l
    rw [pad_width] at wa
    have wv := Pole.width_nonneg V.prop
    have wx : M + 12*V.val.width ≤ x.val := le_max_right ..
    rw [Twist.width_sub,Pi.sub_apply,bar_width]
    split
    · linarith [mul_le_mul_of_nonneg_right hu wv]
    · linarith
  exact ⟨by simp [picture,bar_seam],w i,w j⟩

#print axioms ample

end Harbater.Window
