module
public import Harbater.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairWide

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

open Log P3 P3.CoeffMod Realization Box Rect Subobject Filter
variable (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m]

abbrev faceLe {D E : Pole × Pole} (h : D ≤ E) : picture D ⟶ picture E :=
  homOfLE ⟨pairBox_mono h,le_rfl⟩

lemma view_pull {D E : Pole × Pole} (h : D ≤ E)
    (U : Subobject ((H0 (film R k m)).obj (picture E))) :
    view R k m D (U.pull ((H0 (film R k m)).map (faceLe h))) =
      (view R k m E U).pull ((R.pairSheet k m).incl h) := by
  apply R.ambient.injective
  rw [ambient_pull]
  simp only [view,OrderIso.trans_apply,OrderIso.apply_symm_apply,pushOrderIso_apply]
  have t : (H0 (film R k m)).map (faceLe h) ≫ (pane R k m E).hom =
    (pane R k m D).hom ≫ ((R.pairSheet k m).incl h).hom :=
    (lens R k m).hom.naturality (homOfLE (pairBox_mono h))
  have w : (pane R k m D).inv ≫ (H0 (film R k m)).map (faceLe h) =
      ((R.pairSheet k m).incl h).hom ≫ (pane R k m E).inv := by
    rw [← cancel_mono (pane R k m E).hom, Category.assoc,t,
      Iso.inv_hom_id_assoc, Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [push_iso,push_iso,← pull_comp,← pull_comp,w]

def duo (X : Pole × Pole) (hx : 0 ≤ X) : Cut Board :=
  ⟨picture X,⟨by intro i; cases i; exact hx.1; exact hx.2,le_rfl⟩⟩

lemma minus_duo (D X : Pole × Pole) (hx : 0 ≤ X) :
    picture D - (duo X hx).val = picture (D-X) := by
  change Twist.rectangle (pairBox D) - Twist.rectangle (pairBox X) = _
  rw [← Twist.rectangle_sub]
  exact congrArg Twist.rectangle (by funext i; cases i <;> rfl)

lemma image_same {T C : Type*} [Preorder T] [Category* C] [Abelian C] (H : T ⥤ C)
    {d e f : T} (h : d = e) (a : d ⟶ f) (b : e ⟶ f) :
    imageSubobject (H.map a) = imageSubobject (H.map b) := by
  subst e
  rw [Subsingleton.elim a b]

lemma measure_lower {X : Pole × Pole} (hx : 0 ≤ X) (D : Pole × Pole) :
    view R k m D (incImage (H0 (film R k m)) (picture D) (duo X hx)) =
    (R.pairSheet k m).lower D X := by
  rw [incImage_eq, PairSheet.lower_eq_cut _ _ _ hx, ← view_image, (view R k m D).injective.eq_iff]
  exact image_same _ (minus_duo D X hx) _ _

lemma duoL (X : Cut Pole) : duo (X.val,0) ⟨X.prop,le_rfl⟩ = mark false X := by
  apply Subtype.ext
  change Twist.rectangle (pairBox (X.val,0)) = Twist.unary false X.val
  unfold Twist.unary
  congr 1
  funext i; cases i <;> simp

lemma duoR (X : Cut Pole) : duo (0,X.val) ⟨le_rfl,X.prop⟩ = mark true X := by
  apply Subtype.ext
  change Twist.rectangle (pairBox (0,X.val)) = Twist.unary true X.val
  unfold Twist.unary
  congr 1
  funext i; cases i <;> simp

#print axioms view_pull

end Harbater.Window
