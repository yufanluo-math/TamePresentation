module
public import Harbater.Ample
public import Harbater.Other
public import Harbater.Synchronize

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

def Via (k : Bool ↪ ℝ) (D : Pole × Pole) (i : Bool) (V : Cut Pole)
    (xs : E.G → R.B.up.L U (cyc m)) (w : Place E) : Prop :=
  ∃ y : R.B.up.L U (cyc m), fits k D y ∧
    spanLabel k D y ≤ focus R k m D (bar i (atom V w) (clipR 12)) ∧
    ∀ g l : E.G, g • w = l • w →
      ∀ u v, xs g u = xs g v → y u = y v → xs l u = xs l v

lemma carry (h : D ≤ D') {x : R.B.up.L U (cyc m)} {p : Cut Board}
    (hx : fits k D x) (hp : spanLabel k D x ≤ focus R k m D p) :
    spanLabel k D' x ≤ focus R k m D' p := by
  let v := duo (D'-D) (sub_nonneg.mpr h)
  have e : picture D + v.val = picture D' := by
    change picture D + picture (D'-D) = _
    rw [← pic_add,add_sub_cancel]
  exact (span_grow h e hx hp).trans (focus_anti (le_add_of_nonneg_right bot_le))

lemma unite (i : Bool) (V W : Cut Pole) (x : Cut ℝ) :
    bar i V x + bar i W x = bar i (V+W) x := by
  simp only [bar,AddMonoidHom.comp_apply,← map_add]
  apply congrArg (mark i)
  apply Subtype.ext
  exact (smul_add x.val V.val W.val).symm

lemma via_expand (w : Place E) (full : W w + atom V w = V)
    (hy : Via k refBox i V xs w) (hl : refBox + leg i (bars (W w) (clipR 12)) ≤ D) :
    ∃ y : R.B.up.L U (cyc m), fits k D y ∧
      spanLabel k D y ≤ focus R k m D (bar i V (clipR 12)) ∧
      ∀ g l : E.G, g • w = l • w →
        ∀ u v, xs g u = xs g v → y u = y v → xs l u = xs l v := by
  obtain ⟨y,fy,gy,h⟩ := hy
  have a := leg_le refBox i (bars (W w) (clipR 12))
  have e : picture refBox + (bar i (W w) (clipR 12)).val =
      picture (refBox + leg i (bars (W w) (clipR 12))) := pic_rise ..
  have g := span_grow a e fy gy
  rw [unite,add_comm (atom V w),full] at g
  exact ⟨y,fits_mono (a.trans hl) fy,carry hl (fits_mono a fy) g,h⟩

#print axioms via_expand

end Harbater.Window
