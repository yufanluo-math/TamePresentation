module
public import Harbater.Budget
public import Harbater.Boost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairBasic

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

lemma point_width (w : Place E) : (point w).val.width = E.mass w := by
  simp [point,Cell.width_pole]

variable (hb : R.b = 1) (hm : 1 < m)
include hb hm

lemma top_size : SharedCat.size (⊤ : Mask R k m refBox) = 1 := by
  rw [size_top,(one_tight R k m hb hm).lengths]
  simp [refBox]

lemma mark_size (i : Bool) (V : Cut Pole) :
    SharedCat.size (focus R k m refBox (mark i V)) = (1 - V.val.width)⁺ := by
  cases i
  · rw [← duoL,focus,measure_lower,PairSheet.size_lower _ _ _
      (show 0 ≤ (V.val,(0:Pole)) from ⟨V.prop,le_rfl⟩),(one_tight R k m hb hm).lengths]
    simp [refBox]
  · rw [← duoR,focus,measure_lower,PairSheet.size_lower _ _ _
      (show 0 ≤ ((0:Pole),V.val) from ⟨le_rfl,V.prop⟩),(one_tight R k m hb hm).lengths]
    simp [refBox]

lemma pin_size (i : Bool) (w : Place E) (t : Cut ℝ) :
    SharedCat.size (focus R k m refBox (pinOn i w t)) = (1 - t.val * E.mass w)⁺ := by
  change SharedCat.size (focus R k m refBox (mark i (bars (point w) t))) = _
  rw [mark_size hb hm]
  change (1 - (t.val • (point w).val).width)⁺ = _
  rw [Pole.width_smul,point_width]

lemma pin_zero (i : Bool) (w : Place E) (h : 1 ≤ t.val * E.mass w) :
    focus R k m refBox (pinOn i w t) = ⊥ := by
  rw [← size_eq_zero,pin_size hb hm,posPart_eq_zero.mpr (sub_nonpos.mpr h)]

lemma cost_pin (i : Bool) (w : Place E) (t : Cut ℝ) :
    edefect (showMask R k m refBox ⊤)
      (showMask R k m refBox (focus R k m refBox (pinOn i w t))) ≤
      ENNReal.ofReal (testLog m * (t.val * E.mass w)) := by
  let Z := focus R k m refBox (pinOn i w t)
  have l : showMask R k m refBox Z ≤ showMask R k m refBox ⊤ :=
    (R.labelChart_le m _ _).mpr le_top
  have h := esize_inf_add_edefect (showMask R k m refBox ⊤) (showMask R k m refBox Z)
  rw [inf_eq_right.mpr l] at h
  have key (X : Mask R k m refBox) : esize (showMask R k m refBox X) =
      ENNReal.ofReal (testLog m * SharedCat.size X) := R.esize_labelChart m X
  rw [key,key,top_size hb hm,mul_one] at h
  apply (ENNReal.add_le_add_iff_left (a := ENNReal.ofReal (testLog m * SharedCat.size Z))
      ENNReal.ofReal_ne_top).mp
  rw [h,← ENNReal.ofReal_add (mul_nonneg (testLog_pos _).le (SharedCat.size_nonneg Z))
    (mul_nonneg (testLog_pos _).le (mul_nonneg t.prop (E.mass_pos w).le)),← mul_add]
  apply ENNReal.ofReal_le_ofReal
  apply le_mul_of_one_le_right (testLog_pos _).le
  rw [show SharedCat.size Z = _ from pin_size hb hm i w t,← sub_le_iff_le_add]
  exact le_posPart _

#print axioms cost_pin

end Harbater.Window
