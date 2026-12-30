module
public import Harbater.Board
public import Harbater.Leap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Stats
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistWidth

@[expose] public noncomputable section
namespace Harbater.Window
open Tame Real
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.SharedCat BSD.P2
open scoped Classical Cut
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

variable {E : Level} {n : ℕ} {S : Support} {i j : Bool}

open _root_.CategoryTheory CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
variable {D : Type*} [Category* D] [Abelian D] {R : ChDiagram Board D}

abbrev Good (R : ChDiagram Board D) := IsFrame (0 : Bool → ℝ) 0 FrameRule R

def unitBox : Board := Twist.rectangle (fun _ => Pole.H)

lemma ij_all (hij : i ≠ j) : ({i,j} : Set Bool) = Set.univ := by
  cases i <;> cases j <;> first | contradiction | ext a; cases a <;> simp

lemma pair_wide (hij : i ≠ j) {d : Board} {a b : ℝ}
    (hx : Allowance (d.seam i j) a b) (hi : a ≤ d.width i) (hj : b ≤ d.width j) :
    d.Wide := by
  unfold Twist.Wide Twist.WideWith
  rw [← ij_all hij]
  exact Synthetic.bigOn_pair hij hx hi hj

lemma neg_vanish (f : Good R) {d : Board} (h : (-d).Wide) {k : ℤ} (hk : k < 2) :
    IsZero ((cohom R k).obj d) := by
  have a : (R.obj d).IsGE 2 := by
    simpa [Set.ncard_univ,Nat.card_eq_fintype_card] using f.lower (D := d) h
  exact CochainComplex.isZero_of_isGE _ 2 k hk

lemma pos_vanish (f : Good R) {d : Board} (h : d.Wide) {k : ℤ} (hk : 0 < k) :
    IsZero ((cohom R k).obj d) := by
  have a := (f.toInertia.inZero h).2
  exact CochainComplex.isZero_of_isLE _ 0 k hk

lemma width_i (hij : i ≠ j) (s : Seam) :
    (Twist.pair (P := Pole) i j s).width i = s.mu := by simp [hij,Seam.mass_eq]
lemma width_j (hij : i ≠ j) (s : Seam) :
    (Twist.pair (P := Pole) i j s).width j = s.nu := by simp [hij,Seam.mass_eq]

lemma seam_inc (s : Cut Seam) (hij : i ≠ j) (V : Pole) :
    ((unitBox - (seamCut (P := Pole) i j s).val) - Twist.unary j V).seam i j =
      -s.val := by simp [unitBox,hij]

lemma negative_width (s : Cut Seam) (hij : i ≠ j) (hs : 1 < s.val.mu)
    {V : Pole} (hv : 1 + (s.val.allow (s.val.mu-1)).total.nu ≤ V.width) :
    (-((unitBox - (seamCut (P := Pole) i j s).val) - Twist.unary j V)).Wide := by
  apply pair_wide hij (a := (s.val.allow (s.val.mu-1)).total.mu)
    (b := (s.val.allow (s.val.mu-1)).total.nu)
  · simp only [Twist.seam_neg,SeamTuple.neg_apply,seam_inc s hij,neg_neg]
    exact s.val.allow_allowance _
  · simp [unitBox,hij,Seam.mass_eq]
    linarith [s.val.allow_mu (sub_pos.mpr hs)]
  · simp [unitBox,hij,Seam.mass_eq]
    linarith [Profile.nu_nonneg (p := s.val.toProfile) s.prop]

def atRat (p : Nat.Primes) : Cut Pole :=
  ⟨Pole.atBase (.finite (ratPlace p)),Pole.atBase_nonneg _⟩

lemma remote (s : Cut Seam) (hij : i ≠ j) (hs : 1 < s.val.mu) (f : Good R)
    (v : IPlace E) (a : Cut ℝ) :
    IsZero ((Slot.branch R (bar j (point (.infinite v)) a)).obj
      (unitBox - (seamCut (P := Pole) i j s).val)) := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  let m := 1 + (s.val.allow (s.val.mu-1)).total.nu
  let t : Cut ℝ := ⟨max m 0,le_max_right ..⟩
  let V := bars (atRat p) t
  have vap : apart V.val (pt (.infinite v) a.val) := by
    apply pin_apart ((Pole.isPin_atBase _).smul _)
      ((Pole.atLevel_atBase _ _).smul _) (pt_level (.infinite v) a.val)
    intro w
    rw [pt_down]
    by_cases e : w = .infinite v
    · subst w
      left

      have hh : (Place.infinite v).below ℚ = Place.infinite ratInf :=
        congrArg Place.infinite (Subsingleton.elim ..)
      simp [Pole.down_atBase,hh]
    · exact .inr (ite_eq_right e)
  have ac : SlotAcyclic R [mark j V,bar j (point (.infinite v)) a] :=
    f.cr j (p := V) (q := bars (point (.infinite v)) a) vap
  apply Slot.blank_of_remote ac
  · exact neg_vanish f (negative_width s hij hs (V := V.val) (by
      change m ≤ (t.val • Pole.atBase _).width
      simp [t])) (by decide : (0:ℤ) < 2)
  · apply neg_vanish f _ (by decide : (1:ℤ) < 2)
    change (-(_ - Twist.unary j V.val - Twist.unary j (pt (.infinite v) a.val))).Wide
    rw [← sub_add_eq_sub_sub,← Twist.unary_add]
    apply negative_width s hij hs
    rw [Pole.width_add]
    exact le_add_of_le_of_nonneg (by change m ≤ (t.val • Pole.atBase _).width; simp [t])
      (Pole.width_nonneg (pt_nn _ a.prop))

#print axioms remote

end Harbater.Window
