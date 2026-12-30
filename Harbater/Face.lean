module
public import Harbater.Dye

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

lemma dye_start (g : s) :
    dye s r (face g 0 1) = fleck g.val r := by
  apply Subtype.ext
  funext l
  rw [dye_val,fleck_val]
  split
  next w =>
    have e : (⟨l,w⟩ : s) = g ↔ l = g.val := Subtype.ext_iff
    by_cases u : l = g.val <;> simp [face,e,u]
  next w =>
    have e : l ≠ g.val := by rintro rfl; exact w g.property
    simp [e]

lemma dye_diag (g : s) : fleck g.val r ≤ dye s r (face g a 1) := by
  intro l
  rw [fleck_val]
  split
  · subst l
    rw [dye_at]
    simp [face]
  · exact (dye s r (face g a 1)).prop l

lemma close_face (g : s) (ha : 0 ≤ a) (hb : a ≤ 1) :
    palette (s.erase g.val) (clipR ((1-(a:ℝ))*r.val)) +
      dye s r (face g a 1) = palette s r := by
  have a0 : 0 ≤ (a:ℝ) := by exact_mod_cast ha
  have a1 : (a:ℝ) ≤ 1 := by exact_mod_cast hb
  apply Subtype.ext
  funext l
  change (palette _ _).val l + (dye _ _ _).val l = _
  rw [palette_val,dye_val,palette_val,clipR_val (mul_nonneg (sub_nonneg.mpr a1) r.prop)]
  by_cases h : l ∈ s
  · by_cases e : l = g.val
    · subst l; simp [face,g.prop]
    · have ne : (⟨l,h⟩ : s) ≠ g := fun u => e (congrArg Subtype.val u)
      simp [h,e,face,ne,max_eq_right a0]
      ring
  · simp [h]

lemma separate_fleck (g : E.G) (s : Finset E.G) (h : g ∉ s) (x y : Cut ℝ) :
    Two (palette s x).val (fleck g y).val := by
  intro l; rw [fleck_val,palette_val]
  by_cases e : l = g
  · subst l; simp [h]
  · exact .inr (ite_eq_right e)

lemma bound_fleck (g : E.G) (s : Finset E.G) (h : g ∉ s) {x y z : Cut ℝ}
    (hx : x ≤ z) (hy : y ≤ z) :
    Below ((palette s x).val+(fleck g y).val) z.val := by
  intro l
  rw [Pi.add_apply,fleck_val,palette_val]
  by_cases e : l = g
  · subst l; simpa [h] using (show y.val ≤ z.val from hy)
  rw [ite_eq_right e,add_zero]
  split
  · exact hx
  · exact z.prop

lemma total_cap_for {B : ℝ} (s : Finset E.G) (g : E.G) (h : (r+t).val ≤ B) :
    Below (palette s r + fleck g t).val B := by
  intro l
  change (palette s r).val l + (fleck g t).val l ≤ B
  rw [palette_val,fleck_val]
  have hr : r.val + t.val ≤ B := h
  refine le_trans (add_le_add ?_ ?_) hr
  · split <;> [exact le_rfl;exact r.prop]
  · split <;> [exact le_rfl;exact t.prop]

lemma total_cap (s : Finset E.G) (g : E.G) (h : r+t ≤ 1) :
    Below (palette s r + fleck g t).val 1 := total_cap_for s g (r := r) (t := t) h

#print axioms close_face

end Harbater.Window
