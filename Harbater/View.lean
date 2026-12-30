module
public import Harbater.Boost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.PairInputs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MatrixRectangle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.StudioPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval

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
variable (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m]

abbrev film := RΓ (R.studio (cyc m) (AxBlock.of k))
abbrev picture (D : Pole × Pole) := Twist.rectangle (pairBox D) (S := Seam)

def lens :
    P3.rects ⋙ H0 (film R k m) ≅
      (Box.window_mono (r := R.ref) k).functor ⋙ (R.labelDiagram (cyc m)) := by
  let M := cyc m
  let B := AxBlock.of k
  let T := R.sample M B.s
  let α : P3.rects ⋙ H0 (film R k m) ≅
      P3.rects ⋙ P2.Γ (R.studio M B) := Functor.isoWhiskerLeft _ (ΓzeroIso _)
  let β : P3.rects ⋙ P2.Γ (R.studio M B) ≅
      P3.rects ⋙ (P2.Γ (R.frame.mat B) ⋙ T) :=
    Functor.isoWhiskerLeft _ (R.studioTxn M B).iso.symm
  let γ : (P3.rects ⋙ P2.Γ (R.frame.mat B)) ⋙ T ≅
      (R.rectDeck B ⋙ reps _) ⋙ T := Functor.isoWhiskerRight (R.rectΓ B) T
  let δ := Functor.isoWhiskerLeft (R.rectDeck B) (R.sampleRep M B.s)
  let ε := Functor.isoWhiskerLeft (Box.window_mono (r := R.ref) k).functor (R.evalRectIso M)
  exact α ≪≫ β ≪≫ γ ≪≫ δ ≪≫ ε

def pane (D : Pole × Pole) :
    (H0 (film R k m)).obj (picture D) ≅ ((R.pairSheet k m).obj D).obj :=
  (lens R k m).app (pairBox D)

def view (D : Pole × Pole) :
    Subobject ((H0 (film R k m)).obj (picture D)) ≃o
      Subobject ((R.pairSheet k m).obj D) :=
  (pushOrderIso (pane R k m D).hom).trans R.ambient.symm

lemma view_image {D E : Pole × Pole} (h : E ≤ D) :
    view R k m D (imageSubobject ((H0 (film R k m)).map
      (homOfLE (show picture E ≤ picture D from ⟨pairBox_mono h,le_rfl⟩)))) =
    (R.pairSheet k m).cut h := by
  apply R.ambient.injective
  rw [view, OrderIso.trans_apply, OrderIso.apply_symm_apply, pushOrderIso_apply]
  change _ = R.ambient (imageSubobject ((R.pairSheet k m).toFunctor.map (homOfLE h)))
  rw [ambient_image, ← image_comp]
  have he := (lens R k m).hom.naturality (homOfLE (pairBox_mono h))
  exact (congrArg (fun f => imageSubobject f) he).trans (image_comp_epi _ _)

#print axioms view_image

end Harbater.Window
