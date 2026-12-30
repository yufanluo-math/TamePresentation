module
public import Harbater.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Agrees.Formulas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Nil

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

lemma size_cut (D : Pole × Pole) (x : Cut Board) :
    SharedCat.size (view R k m D (incImage (H0 (film R k m)) (picture D) x)) =
      (elen ((H0 (film R k m)).obj (picture D - x.val))).toReal / testLog m := by
  rw [R.test_size,view,OrderIso.trans_apply,OrderIso.apply_symm_apply,pushOrderIso_apply,
    esize_push_of_mono,incImage]
  have h := R.studio_frame (cyc m) (AxBlock.of k)
  have : Mono ((H0 (film R k m)).map (backStep (picture D) x)) := h.mono_H0 _
  rw [esize_push_of_mono,esize_top]

def area (d : Board) : ℝ := d.width false * d.width true - (d.seam false true).energy

lemma balance (hb : R.b = 1) (hm : 1 < m) (d : Board) :
    ((LocalLen.gauge R.sat.RAb).slotStat (film R k m)).euler [] d =
      testLog m * area d := by
  have h := (R.studio_priced (cyc m) (AxBlock.of k)).agrees
  rw [show Finset.univ = ({false,true} : Finset Bool) by decide] at h
  have hr := h.rr_pair (by decide) d
  rw [hb,one_pow, div_one, show Nat.card (cyc m) = m from Nat.card_zmod m] at hr
  rw [testLog_eq hm]
  exact hr

lemma measure (hb : R.b = 1) (hm : 1 < m) (D : Pole × Pole) (x : Cut Board)
    (hw : (picture D - x.val).Wide) :
    SharedCat.size (view R k m D (incImage (H0 (film R k m)) (picture D) x)) =
      area (picture D - x.val) := by
  let d := picture D - x.val
  let X := R.studio (cyc m) (AxBlock.of k)
  have h := R.studio_priced (cyc m) (AxBlock.of k)
  have hc : Concentrated X d := h.frame.toInertia.inZero hw
  rw [size_cut]
  change (LocalLen.gauge R.sat.RAb).len (((H0 (film R k m)).obj d)) / testLog m = _
  rw [(LocalLen.gauge R.sat.RAb).iso ((ΓzeroIso X).app d),h.len_of_concentrated hc,
    balance R k m hb hm, mul_div_cancel_left₀ _ (testLog_pos _).ne']

lemma area_edge (D : Pole × Pole) (s : Cut Seam) :
    area (picture D - (seamCut (P := Pole) false true s).val) =
      (Rx.ofSeam s.val.toProfile).B D := by
  unfold area
  change (picture D - Twist.pair false true s.val).width false *
    (picture D - Twist.pair false true s.val).width true -
    ((picture D - Twist.pair false true s.val).seam false true).energy = _
  simp [picture,Rx.B,Rx.predLen,Seam.mass_eq,Profile.energy_neg]

lemma eventually_room (s : Cut Seam) :
    ∀ᶠ D in wideRects, (picture D - (seamCut (P := Pole) false true s).val).Wide := by
  let a := (s.val.allow 1).total.mu
  let b := (s.val.allow 1).total.nu
  refine eventually_wideRects.mpr ⟨max (a+s.val.mu) (b+s.val.nu),fun D hx hy => ?_⟩
  apply pair_wide (by decide : false ≠ true) (a := a) (b := b)
  · simpa [picture] using (s.val.allow_allowance 1).neg
  · simpa [picture,Seam.mass_eq,le_sub_iff_add_le] using (le_max_left _ _).trans hx
  · simpa [picture,Seam.mass_eq,le_sub_iff_add_le] using (le_max_right _ _).trans hy

#print axioms measure

lemma one_tight (hb : R.b = 1) (hm : 1 < m) :
    (R.pairSheet k m).IsTight 1 := by
  have h := (R.pairSheet_sharp k m hm).toIsTight
  rw [factor_bool,R.mass_ref,hb,inv_one,mul_one] at h
  exact h

lemma slice_eventually (hb : R.b = 1) (hm : 1 < m) (s : Cut Seam) (hc : s.val.Compact) :
    ∀ᶠ D in wideRects, slice R k m D s = (R.pairSheet k m).vanish D s.val.toProfile := by
  have h := one_tight R k m hb hm
  filter_upwards [test_eventual R k m s hc,eventually_room s,
    h.eventualLength (p := s.val.toProfile) s.prop s.val.smooth hc] with D le room vol
  refine eq_of_le_of_size_eq le ?_
  rw [vol,one_mul, slice, measure R k m hb hm _ _ room, area_edge]

theorem tests (hb : R.b = 1) (hm : 1 < m) (D : Pole × Pole)
    (s : Cut Seam) (hc : s.val.Compact) :
    slice R k m D s = (R.pairSheet k m).vanish D s.val.toProfile := by
  obtain ⟨E,h,he⟩ := exists_anchorRise D (slice_eventually R k m hb hm s hc)
  have t := one_tight R k m hb hm
  rw [← pull_slice R k m h.le,he,t.pullback s.prop s.val.smooth]

#print axioms tests

end Harbater.Window
