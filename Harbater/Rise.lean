module
public import Harbater.Scale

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
variable {D' D'' : Pole × Pole} {x : R.B.up.L U (cyc m)}

lemma show_push (h : D ≤ D') (Z : Mask R k m D) :
    showMask R k m D' (push ((R.pairSheet k m).incl h) Z) = showMask R k m D Z := by
  have l : R.pairWindow k D ≤ R.pairWindow k D' := Box.window_mono _ (pairBox_mono h)
  have e : ((R.pairSheet k m).incl h).hom ≫ R.embed (R.pairWindow k D') (cyc m) =
      R.embed (R.pairWindow k D) (cyc m) := R.labelDiagram_embed (cyc m) l.hom
  unfold showMask Realization.labelChart
  rw [ambient_push,← push_comp,e]; rfl

lemma fits_mono (h : D ≤ D') (hx : fits k D x) : fits k D' x := by
  rw [← occurs_top,occurs] at hx ⊢
  rw [← show_push h] at hx
  exact Subobject.part_mono ((R.labelChart_le m _ _).mpr le_top) hx

lemma span_up (h : D ≤ D') (hx : fits k D x) :
    push ((R.pairSheet k m).incl h) (spanLabel k D x) = spanLabel k D' x := by
  have hx' := fits_mono h hx
  apply le_antisymm
  · rw [push_le_iff_le_pull,span_le hx,occurs,← show_push h,
      ← top_inf_eq (Subobject.pull ((R.pairSheet k m).incl h) (spanLabel k D' x)),
      push_inf_pull,showMask,Realization.labelChart_inf]
    rw [Subobject.part_inf]
    exact ⟨by
      change occurs k D' x (push ((R.pairSheet k m).incl h) ⊤)
      rw [occurs,show_push]; exact occurs_top.mpr hx,(span_le hx').mp le_rfl⟩
  · rw [span_le hx',occurs,show_push]
    exact (span_le hx).mp le_rfl

variable [R.World]

lemma view_push (h : D ≤ D')
    (Z : Subobject ((H0 (film R k m)).obj (picture D))) :
    push ((R.pairSheet k m).incl h) (view R k m D Z) =
      view R k m D' (push ((H0 (film R k m)).map (faceLe h)) Z) := by
  apply eq_of_forall_ge_iff
  intro W
  obtain ⟨V,rfl⟩ := (view R k m D').surjective W
  rw [push_le_iff_le_pull,← view_pull,(view R k m D).le_iff_le,
    (view R k m D').le_iff_le,push_le_iff_le_pull]

lemma focus_up (h : D ≤ D') {u : Cut Board} (he : picture D + u.val = picture D')
    (v : Cut Board) :
    push ((R.pairSheet k m).incl h) (focus R k m D v) = focus R k m D' (v+u) := by
  rw [focus,view_push,Widen.push_inc _ he]; rfl

lemma span_grow (h : D ≤ D') {u : Cut Board} (he : picture D + u.val = picture D')
    {v : Cut Board} (hx : fits k D x) (hv : spanLabel k D x ≤ focus R k m D v) :
    spanLabel k D' x ≤ focus R k m D' (v+u) := by
  rw [← span_up h hx,← focus_up h he]
  exact push_mono _ hv

#print axioms span_up
#print axioms span_grow

end Harbater.Window
