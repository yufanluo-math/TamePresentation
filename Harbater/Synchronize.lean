module
public import Harbater.Finish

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

lemma synchronize {B : ℝ} (hb : R.b = 1) (hm : 1 < m)
    (hij : i ≠ j) (paid : Paid E n i j V) (room : Room D i j E n V)
    (space : SpaciousFor D' i j E n B)
    (hr' : r ≤ 1) (hr : (r+clipR δ).val ≤ B) (hd : 0 < δ) (l : ℕ) (hl : ((l:ℚ)+1)*δ = 1)
    (up : D ≤ D') (hu : picture D + (bar i V (clipR δ)).val = picture D')
    (X : s → Mask R k m D) (Y : Mask R k m D)
    (hy : Y ≤ focus R k m D (bar i V (clipR 12)))
    (hx : ∀ g : s, X g ≤ focus R k m D (strip i j n g.val r))
    (hs : ∀ g e, Inherits (X g) Y (X e)) (g : s) :
    push ((R.pairSheet k m).incl up) (X g) ≤ dest R k m D' i j n s g.val r (clipR δ) := by
  have : Nonempty s := ⟨g⟩
  let C := planes R k m hij paid room s hr'
  have start (e : s) : X e ≤ C.Z (face e 0 1) := by
    change _ ≤ focus R k m D (paint i j n (dye s r (face e 0 1)))
    rw [dye_start]
    exact hx e
  have tr := planes_transfer hb hm hij paid room hr' X Y hy hs
  rw [push_le_iff_le_pull]
  apply C.synchronous X start tr g δ l hd hl
  · have hle : 0 ≤ 1-δ := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) l) hd.le]
    change focus R k m D (paint i j n (dye s r (face g (1-δ) 1))) ≤ _
    rw [← push_le_iff_le_pull,focus_up up hu]
    have z := finish_slope (R := R) (k := k) (m := m) paid space g hr' hr hd.le hle le_rfl
    rw [sub_sub_cancel] at z
    exact z
  · intro t ht ht'
    let b := dye s r (face g t 1)
    let u := clipR ((1-t : ℚ):ℝ)
    change focus R k m D (paint i j n b) ⊓ focus R k m D (mark i (bars V u)) ≤ _
    rw [← push_le_iff_le_pull,focus_pin hij n b (bars V u),focus_up up hu]
    refine le_trans (focus_anti ?_) (finish_slope paid space g hr' hr hd.le ht ht')
    exact le_add_of_nonneg_right bot_le

#print axioms synchronize

end Harbater.Window
