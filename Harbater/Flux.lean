module
public import Harbater.Triangle
public import Harbater.Defect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Length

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
variable {i j : Bool} {n : ℕ} {E : Level} {p q : Cut Board}

abbrev stat := (LocalLen.gauge R.sat.RAb).slotStat (film R k m)

def branchLen (d : Board) (p : Cut Board) :=
  (elen ((Slot.branch (film R k m) p).obj d)).toReal

def mass0 (d : Board) := (elen ((H0 (film R k m)).obj d)).toReal

lemma film_works : (LocalLen.gauge R.sat.RAb).WorksOn (film R k m) :=
  (R.studio_priced (cyc m) (AxBlock.of k)).works

lemma branchLen_finite (d : Board) (p : Cut Board) :
    elen ((Slot.branch (film R k m) p).obj d) ≠ ∞ := film_works R k m [p] d 0

lemma mass_finite (d : Board) :
    elen ((H0 (film R k m)).obj d) ≠ ∞ := (film_works R k m).nil d 0

omit [NeZero m] in
lemma branchLen_nn (d : Board) (p : Cut Board) : 0 ≤ branchLen R k m d p :=
  ENNReal.toReal_nonneg

lemma delta_euler (d : Board) (p : Cut Board) (ps : List (Cut Board)) :
    (stat R k m).euler (p::ps) d =
    (stat R k m).euler ps d - (stat R k m).euler ps (d-p.val) := by
  have f := film_good R k m
  exact LocalLen.euler_cons (film_works R k m)
    (fun d => ⟨_,_,f.lower (U := ∅) (by simp),f.upper (U := ∅) (by simp)⟩) p ps d

lemma corner_exact {d : Board} {v : Cut Board} (h : FrameRule p q v) :
    InZero ((KSlot (film R k m) [p,q]).obj d) := by
  have he := (film_good R k m).pair h
  exact ⟨he.ge d,by simpa using he.le d⟩

lemma mass_euler (d : Board) (hw : d.Wide) :
    mass0 R k m d = (stat R k m).euler [] d := by
  have h := (film_good R k m).toInertia.inZero hw
  have := h.1
  have := h.2
  rw [stat,LocalLen.euler_nil, LocalLen.euler_supported _ 0, zpow_zero,one_mul]
  · rfl
  intro a ha
  rcases lt_or_gt_of_ne ha with lt|gt
  · exact CochainComplex.exactAt_of_isGE _ 0 _ lt
  · exact CochainComplex.exactAt_of_isLE _ 0 _ gt

lemma corner_euler (d : Board) {v : Cut Board} (h : FrameRule p q v) :
    (elen ((Slot.corner (film R k m) p q).obj d)).toReal = (stat R k m).euler [p,q] d := by
  have he := corner_exact (d := d) R k m h
  have := he.1
  have := he.2
  rw [stat,LocalLen.euler_slot,LocalLen.euler_supported _ 0,zpow_zero,one_mul]
  · rfl
  intro a ha
  rcases lt_or_gt_of_ne ha with lt|gt
  · exact CochainComplex.exactAt_of_isGE _ 0 _ lt
  · exact CochainComplex.exactAt_of_isLE _ 0 _ gt

#print axioms delta_euler
#print axioms corner_euler

lemma wide_price {d : Board} (p : Cut Board) (hw : (d-p.val).Wide) :
    branchLen R k m d p = mass0 R k m d - mass0 R k m (d-p.val) := by
  have f := film_good R k m
  have mo : Mono ((H0 (film R k m)).map (backStep d p)) := f.mono_H0 _
  have ep : Epi ((Slot.test (film R k m) p).app d) :=
    (SharedCat.Slot.les p (film R k m) d).epi_g 0 (pos_vanish f hw (by decide : (0:ℤ) < 0+1))
  have z : elen ((H0 (film R k m)).obj d) =
      erk ((H0 (film R k m)).map (backStep d p)) + erk ((Slot.test (film R k m) p).app d) :=
    Slot.rk_sum ((SharedCat.Slot.les p (film R k m) d).exact₂ 0)
  rw [erk_of_mono,erk_of_epi] at z
  change _ = _ + elen ((Slot.branch (film R k m) p).obj d) at z
  unfold branchLen mass0
  rw [z,ENNReal.toReal_add (mass_finite R k m (d-p.val)) (branchLen_finite R k m d _)]
  ring

lemma mixed_bound {v : Cut Board} (d : Board) (h : FrameRule q p v) :
    branchLen R k m d p + branchLen R k m d q ≤
      branchLen R k m d (p+q) + (stat R k m).euler [q,p] d := by
  have fin : elen ((Slot.corner (film R k m) q p).obj d) ≠ ∞ :=
    film_works R k m [q,p] d 0
  have z := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨branchLen_finite R k m d (p+q),fin⟩)
    (Slot.branch_price (film R k m) p q d)
  rw [ENNReal.toReal_add (branchLen_finite R k m d _) (branchLen_finite R k m d _),
    ENNReal.toReal_add (branchLen_finite R k m d _) fin,corner_euler R k m d h] at z
  exact z

#print axioms mixed_bound
#print axioms wide_price

end Harbater.Window
