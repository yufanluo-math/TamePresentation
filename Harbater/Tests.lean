module
public import Harbater.ViewLower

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

abbrev slice (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m]
    (D : Pole × Pole) (s : Cut Seam) :=
  view R k m D (incImage (H0 (film R k m)) (picture D)
    (seamCut false true s))

lemma test_guard (s : Cut Seam) (hc : s.val.Compact)
    (D : Pole × Pole) (hl : s.val.mu ≤ D.1.width) (hr : s.val.nu ≤ D.2.width)
    (x y : Tick) (h : s.val.Qual x y) :
    slice R k m D s ≤ (R.pairSheet k m).test D x y := by
  let X : Cut Pole := ⟨x.pole,x.nonneg⟩
  let Y : Cut Pole := ⟨y.pole,y.nonneg⟩
  let I := mark false X
  let J := mark true Y
  have hg : FrameRule I J (seamCut false true s) :=
    .covers (by decide : false ≠ true) hc
      ((Seam.covers_pole ..).mpr ⟨x.nonneg,y.nonneg,h.covers⟩)
  have f : Good (film R k m) := R.studio_frame _ _
  have he : picture D - I.val - J.val = picture (D - (x.pole,0) - (0,y.pole)) := by
    dsimp only [I,J]
    rw [← duoL,← duoR,minus_duo,minus_duo]
  have hw : (picture D-I.val-J.val).Wide := by
    rw [he,picture,Twist.wide_rectangle]
    intro b
    cases b
    · change 0 ≤ (D.1 - x.pole - 0).width
      rw [sub_zero,Pole.width_sub]
      exact sub_nonneg.mpr ((h.covers.width_le_mu s.prop y.pole_pos).trans hl)
    · change 0 ≤ (D.2 - 0 - y.pole).width
      rw [sub_zero,Pole.width_sub]
      exact sub_nonneg.mpr ((h.covers.width_le_nu s.prop x.pole_pos).trans hr)
  rw [PairSheet.test,PairSheet.testOn,← measure_lower R k m (show (0:Pole × Pole) ≤
    (x.pole,0) from ⟨x.nonneg,le_rfl⟩),
    ← measure_lower R k m (show (0:Pole × Pole) ≤ (0,y.pole) from ⟨le_rfl,y.nonneg⟩)]
  rw [← (view R k m D).map_sup]
  unfold slice
  apply (view R k m D).monotone
  rw [duoL X,duoR Y]
  exact (f.guard hg).incidence _ 0 (pos_vanish f hw (by decide : (0:ℤ) < 0+1))

lemma test_eventual (s : Cut Seam) (hc : s.val.Compact) :
    ∀ᶠ D in wideRects, slice R k m D s ≤
      (R.pairSheet k m).vanish D s.val.toProfile := by
  refine eventually_wideRects.mpr ⟨max s.val.mu s.val.nu,fun D hD hD' => ?_⟩
  exact PairSheet.le_vanish.mpr (test_guard R k m s hc D
    (le_trans (le_max_left ..) hD) (le_trans (le_max_right ..) hD'))

#print axioms test_eventual

lemma pull_by_pin {C : Type*} [Category* C] [Abelian C] {H : ChDiagram Board C}
    (f : Good H) {D E : Board} (l : D ⟶ E) {s : Cut Seam} (j : Bool) (v : Cut Pole)
    (he : D + (mark j v).val = E) :
    pull ((H0 H).map l) (incImage (H0 H) E (seamCut false true s)) =
      incImage (H0 H) D (seamCut false true s) := by
  have hc : Contact (seamCut false true s) (mark j v) := by
    cases j
    · exact Contact.seam (by decide : false ≠ true) _ _
    · rw [← seamCut_rev]
      exact Contact.seam (by decide : true ≠ false) _ _
  exact Slot.inc_pull (SlotNonneg.cartSq_clean (f.single (mark_one j v)).ge
    (SlotNonneg.perm (f.contact hc).ge (.swap ..))) he l

lemma pull_slice {D E : Pole × Pole} (h : D ≤ E) (s : Cut Seam) :
    pull ((R.pairSheet k m).incl h) (slice R k m E s) = slice R k m D s := by
  let F : Pole × Pole := (E.1,D.2)
  let l : D ≤ F := ⟨h.1,le_rfl⟩
  let r : F ≤ E := ⟨le_rfl,h.2⟩
  let X : Cut Pole := ⟨E.1-D.1,sub_nonneg.mpr h.1⟩
  let Y : Cut Pole := ⟨E.2-D.2,sub_nonneg.mpr h.2⟩
  have leq : picture D + (mark false X).val = picture F := by
    rw [← duoL,← eq_sub_iff_add_eq,minus_duo]
    congr 1
    ext <;> simp [X,F]
  have req : picture F + (mark true Y).val = picture E := by
    rw [← duoR,← eq_sub_iff_add_eq,minus_duo]
    congr 1
    ext <;> simp [Y,F]
  have f : Good (film R k m) := R.studio_frame _ _
  unfold slice
  rw [← view_pull,show faceLe h = faceLe l ≫ faceLe r from Subsingleton.elim ..,
    Functor.map_comp,pull_comp,pull_by_pin f _ true Y req,pull_by_pin f _ false X leq]

#print axioms pull_slice

end Harbater.Window
