module
public import Harbater.Dimensions

@[expose] public noncomputable section
namespace Harbater.Window
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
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

lemma flat_seam {Q : Board} (hQ : Q.seam i j = 0) (s : Cut Seam) (hij : i ≠ j) (V : Pole) :
    ((Q - (seamCut (P := Pole) i j s).val) - Twist.unary j V).seam i j =
      -s.val := by simp [hQ,hij]

lemma square_negative {Q : Board} (hQ : Q.seam i j = 0)
    (hi : Q.width i = 1) (hj : Q.width j = 1) (s : Cut Seam) (hij : i ≠ j) (hs : 1 < s.val.mu)
    {V : Pole} (hv : 1 + (s.val.allow (s.val.mu-1)).total.nu ≤ V.width) :
    (-((Q - (seamCut (P := Pole) i j s).val) - Twist.unary j V)).Wide := by
  apply pair_wide hij (a := (s.val.allow (s.val.mu-1)).total.mu)
    (b := (s.val.allow (s.val.mu-1)).total.nu)
  · simp only [Twist.seam_neg,SeamTuple.neg_apply,flat_seam hQ s hij,neg_neg]
    exact s.val.allow_allowance _
  · simp [hi,hij,Seam.mass_eq]
    linarith [s.val.allow_mu (sub_pos.mpr hs)]
  · simp [hj,hij,Seam.mass_eq]
    linarith [Profile.nu_nonneg (p := s.val.toProfile) s.prop]

/-- A rational place different from the one below the prescribed mark. -/
lemma away_place (v : Place E) : ∃ p : Place ℚ, v.below ℚ ≠ p := by
  cases v with
  | finite w => exact ⟨.infinite ratInf,by intro h; cases h⟩
  | infinite w => exact ⟨.finite (ratPlace ⟨2,Nat.prime_two⟩),by intro h; cases h⟩

/-- Vanishing before the restriction at a single place. -/
lemma point_vanish {Q : Board} (hQ : Q.seam i j = 0)
    (hi : Q.width i = 1) (hj : Q.width j = 1)
    (s : Cut Seam) (hij : i ≠ j) (hs : 1 < s.val.mu) (f : Good R)
    (v : Place E) (a : Cut ℝ) :
    IsZero ((Slot.branch R (bar j (point v) a)).obj
      (Q - (seamCut (P := Pole) i j s).val)) := by
  obtain ⟨p,hp⟩ := away_place v
  let m := 1 + (s.val.allow (s.val.mu-1)).total.nu
  let t : Cut ℝ := ⟨max m 0,le_max_right ..⟩
  let V := bars (⟨Pole.atBase p,Pole.atBase_nonneg p⟩ : Cut Pole) t
  have vap : apart V.val (pt v a.val) := by
    apply pin_apart ((Pole.isPin_atBase _).smul _)
      ((Pole.atLevel_atBase _ _).smul _) (pt_level v a.val)
    intro w
    rw [pt_down]
    by_cases e : w = v
    · subst w
      left
      simp [Pole.down_atBase,hp]
    · exact .inr (ite_eq_right e)
  have ac : SlotAcyclic R [mark j V,bar j (point v) a] :=
    f.cr j (p := V) (q := bars (point v) a) vap
  have hv : m ≤ V.val.width := by
    change m ≤ (t.val • Pole.atBase p).width
    simp [t]
  apply Slot.blank_of_remote ac
  · exact neg_vanish f (square_negative hQ hi hj s hij hs hv) (by decide : (0:ℤ) < 2)
  · apply neg_vanish f _ (by decide : (1:ℤ) < 2)
    change (-(_ - Twist.unary j V.val - Twist.unary j (pt v a.val))).Wide
    rw [← sub_add_eq_sub_sub,← Twist.unary_add]
    apply square_negative hQ hi hj s hij hs
    rw [Pole.width_add]
    exact le_add_of_le_of_nonneg hv (Pole.width_nonneg (pt_nn _ a.prop))

/-- The restriction is injective at any place, including the finite ones. -/
theorem point_restriction {Q : Board} (hQ : Q.seam i j = 0)
    (hi : Q.width i = 1) (hj : Q.width j = 1)
    (s : Cut Seam) (hij : i ≠ j) (hs : 1 < s.val.mu) (f : Good R)
    (v : Place E) (a : Cut ℝ) :
    Mono ((Slot.nextMap R (seamCut (P := Pole) i j s) (bar j (point v) a)).app Q) :=
  (Slot.next_exact R _ _ _).mono_iff.mpr ((point_vanish hQ hi hj s hij hs f v a).eq_of_src ..)

#print axioms point_restriction

end Harbater.Window
