module
public import Harbater.Descent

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

lemma zone_defect {C T : Type*} [Category* C] [Abelian C] [LengthInf C]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    (A : ChDiagram T C) (d : T) (b p q : Cut T) :
    edefect (Slot.zone A d b p q) (incImage (H0 A) d (q+b)) ≤
      elen ((Slot.branch A q).obj (d-b.val-p.val)) := by
  rw [Slot.zone,← Widen.push_inc _ (sub_add_cancel ..) (backStep d b) q]
  refine le_trans (edefect_push_le _ _ _) ?_
  rw [Slot.pair_ker,← Slot.ker_test A q,← esize_push_eq_edefect]
  refine (esize_mono (push_pull_le ..)).trans ?_
  rw [incImage]
  exact (esize_push_le ..).trans_eq (esize_top _)

lemma view_defect (A B : Subobject ((H0 (film R k m)).obj (picture D))) :
    edefect (showMask R k m D (view R k m D A)) (showMask R k m D (view R k m D B)) =
    edefect A B := by
  have h (X : Subobject ((H0 (film R k m)).obj (picture D))) :
      R.ambient (view R k m D X) = push (pane R k m D).hom X := by
    rw [view,OrderIso.trans_apply,OrderIso.apply_symm_apply,pushOrderIso_apply]
  unfold showMask Realization.labelChart
  erw [edefect_push_of_mono,h A,h B,edefect_push_of_mono]

lemma step_defect (g : E.G) :
    edefect (showMask R k m D (coreZone R k m D i j n g r t))
      (showMask R k m D (focus R k m D (strip i j n g (r+t)))) ≤
    elen ((Slot.branch (film R k m) (strip i j n g t)).obj
      (picture D - (ribbon i j n E r).val)) := by
  rw [coreZone,focus,view_defect,add_comm r t,map_add (strip i j n g)]
  have e : picture D - (strip i j n g r).val - (rest i j n g r).val =
      picture D - (ribbon i j n E r).val := by
    rw [← restore i j n g r,add_comm (rest i j n g r)]
    exact (sub_add_eq_sub_sub ..).symm
  rw [← e]
  exact zone_defect ..

lemma strip_pull (hij : i ≠ j) (g : E.G) (up : D ≤ D')
    (hu : picture D + (bar i V t).val = picture D') :
    Subobject.pull ((R.pairSheet k m).incl up) (focus R k m D' (strip i j n g r)) =
      focus R k m D (strip i j n g r) := by
  have f := film_good R k m
  have h := paint_left hij n (fleck g r) (bars V t)
  have sq := SlotNonneg.cartSq_clean (f.single (mark_one i (bars V t))).ge
    (SlotNonneg.perm (f.contact h).ge (.swap ..))
  rw [focus,← view_pull]
  exact congrArg _ (Slot.inc_pull sq hu (faceLe up))

#print axioms step_defect
#print axioms strip_pull

end Harbater.Window
