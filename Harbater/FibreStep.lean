module
public import Harbater.Expand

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

def Current (k : Bool ↪ ℝ) (i j : Bool) (n : ℕ)
    (r : Cut ℝ) (xs : E.G → R.B.up.L U (cyc m)) : Prop :=
  ∀ g, fits k refBox (xs g) ∧ spanLabel k refBox (xs g) ≤ focus R k m refBox (strip i j n g r)

def nextBox (D : Pole × Pole) (i : Bool) (V : Cut Pole) (t : Cut ℝ) :=
  D + leg i (bars V t)

lemma next_eq (D : Pole × Pole) (i : Bool) (V : Cut Pole) (t : Cut ℝ) :
    picture D + (bar i V t).val = picture (nextBox D i V t) := pic_rise ..

lemma next_le (D : Pole × Pole) (i : Bool) (V : Cut Pole) (t : Cut ℝ) :
    D ≤ nextBox D i V t := leg_le ..

lemma fibre_step (hb : R.b = 1) (hm : 1 < m) (hij : i ≠ j)
    (paid : Paid E n i j V) (avo : Avoid E n i j W) (w : Place E)
    (full : W w + atom V w = V) (g : E.G)
    (hr : r+clipR δ ≤ 1) (hd : 0 < δ) (l : ℕ) (hl : ((l:ℚ)+1)*δ = 1)
    (hx : Current k i j n r xs) (hy : Via k refBox i V xs w)
    (rise : nextBox refBox i (W w) (clipR 12) ≤ D)
    (room : ∀ D', D ≤ D' → Room D' i j E n V) :
    let D₂ := nextBox (nextBox D i V (clipR δ)) i (W w) 1
    spanLabel k D₂ (xs g) ≤
      focus R k m D₂ (ribbon i j n E r) ⊔ focus R k m D₂ (strip i j n g (r+clipR δ)) := by
  let D₁ := nextBox D i V (clipR δ)
  have u := next_le D i V (clipR δ)
  have v := next_le D₁ i (W w) 1
  have up : refBox ≤ D := (next_le ..).trans rise
  have ff (a : E.G) := fits_mono up (hx a).1
  obtain ⟨y,fy,gy,rel⟩ := via_expand w full hy rise
  let X (a : fibre g w) := spanLabel k D (xs a.val)
  have xh (a : fibre g w) : X a ≤ focus R k m D (strip i j n a.val r) :=
    carry up (hx a).1 (hx a).2
  have ih (a b : fibre g w) : Inherits (X a) (spanLabel k D y) (X b) :=
    fun _ hv h₁ h₂ => combine hv (ff _) fy (ff _) h₁ h₂
      (rel _ _ ((fibre_eq g w a).trans (fibre_eq g w b).symm))
  have hr' : r ≤ 1 := le_trans (le_add_of_nonneg_right (show (0:Cut ℝ) ≤ clipR δ from bot_le)) hr
  have a := synchronize (B := 1) hb hm hij paid (room D le_rfl) (room D₁ u).sufficient
    hr' hr hd l hl u (next_eq ..) X _ gy xh ih ⟨g,own_fibre g w⟩
  change push _ (spanLabel k D (xs g)) ≤ _ at a
  rw [span_up u (ff g)] at a
  have b := fill_others (R := R) (k := k) (m := m) avo w g
    (room _ (u.trans v)).sufficient hr v (next_eq ..)
  exact (span_up v (fits_mono u (ff g))).symm.le.trans ((push_mono _ a).trans b)

#print axioms fibre_step

end Harbater.Window
