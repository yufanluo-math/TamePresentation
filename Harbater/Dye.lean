module
public import Harbater.Palette
public import Harbater.Readings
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
open Tame
variable [R.World] {E : Level} {i j : Bool} {n : ℕ}
variable {S : Support} {V : Cut Pole} {b c d : Paint E} {p t : Cut ℝ}
variable {s : Finset E.G} {r : Cut ℝ} {f g : s → ℚ} {a : ℚ}

def dye (s : Finset E.G) (r : Cut ℝ) (f : s → ℚ) : Paint E :=
  ⟨fun h => if z : h ∈ s then r.val * max 0 (f ⟨h,z⟩ : ℝ) else 0,by
    intro h
    change 0 ≤ dite _ _ _
    split
    · exact mul_nonneg r.prop (le_max_left ..)
    · exact le_rfl⟩

lemma dye_val (s : Finset E.G) (r : Cut ℝ) (f : s → ℚ) (h : E.G) :
    (dye s r f).val h = if z : h ∈ s then r.val * max 0 (f ⟨h,z⟩ : ℝ) else 0 := rfl

lemma dye_at (h : s) : (dye s r f).val h = r.val * max 0 (f h : ℝ) :=
  dite_eq_left h.property

lemma dye_out {h : E.G} (z : h ∉ s) : (dye s r f).val h = 0 := dite_eq_right z

lemma dye_mono (r : Cut ℝ) (h : f ≤ g) : dye s r f ≤ dye s r g := by
  intro l
  by_cases w : l ∈ s
  · rw [dye_val,dye_val,dite_eq_left w,dite_eq_left w]
    exact mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (Rat.cast_le.mpr (h _))) r.prop
  · rw [dye_out w,dye_out w]

lemma dye_cap (hr : r ≤ 1) (h : f ≤ Harbater.level s 1) : Below (dye s r f).val 1 := by
  intro l
  by_cases w : l ∈ s
  · rw [dye_val,dite_eq_left w]
    have ha : (f ⟨l,w⟩ : ℝ) ≤ 1 := by exact_mod_cast (show f ⟨l,w⟩ ≤ 1 from h _)
    exact (mul_le_of_le_one_right r.prop (max_le zero_le_one ha)).trans hr
  · rw [dye_out w]; exact zero_le_one

lemma dye_scale (ha : 0 ≤ a) :
    dye s r (atWeight f a) = wash (dye s r f) a := by
  have ha' : 0 ≤ (a:ℝ) := by exact_mod_cast ha
  apply Subtype.ext
  funext l
  change _ = (clipR (a : ℝ)).val * (dye s r f).val l
  rw [clipR_val ha',dye_val,dye_val]
  split
  · simp only [atWeight,Rat.cast_mul,mul_left_comm (a:ℝ) r.val, mul_max_of_nonneg _ _ ha',mul_zero]
  · rw [mul_zero]

lemma dye_incr (hf : Harbater.level s 0 ≤ f) (hg : Harbater.level s 0 ≤ g) :
    dye s r (f-g) + dye s r (f ⊓ g) = dye s r f := by
  apply Subtype.ext
  funext l
  change (dye s r (f-g)).val l + (dye s r (f ⊓ g)).val l = _
  rw [dye_val,dye_val,dye_val]
  split
  next w =>
    have h₁ : 0 ≤ (f ⟨l,w⟩:ℝ) := by exact_mod_cast (show 0 ≤ f ⟨l,w⟩ from hf _)
    have h₂ : 0 ≤ (g ⟨l,w⟩:ℝ) := by exact_mod_cast (show 0 ≤ g ⟨l,w⟩ from hg _)
    simp only [Pi.sub_apply,Pi.inf_apply,Rat.cast_min,Rat.cast_sub,
      ← mul_add,max_eq_right (le_min h₁ h₂),max_eq_right h₁]
    congr 1
    grind
  · rw [add_zero]

lemma dye_two (r : Cut ℝ) (f g : s → ℚ) :
    Two (dye s r (f-g)).val (dye s r (g-f)).val := by
  intro l
  rw [dye_val,dye_val]
  split
  next w =>
    rcases le_total (f ⟨l,w⟩) (g ⟨l,w⟩) with h | h
    · left; simp [h]
    · right; simp [h]
  · exact .inl rfl

#print axioms dye_incr

lemma dye_join (r : Cut ℝ) (hf : Harbater.level s 0 ≤ f) (hg : Harbater.level s 0 ≤ g) :
    dye s r (f-g) + dye s r (g-f) + dye s r (f ⊓ g) = dye s r (f ⊔ g) := by
  rw [add_assoc,inf_comm f g,dye_incr hg hf]
  apply Subtype.ext
  funext l
  change (dye s r (f-g)).val l + (dye s r g).val l = _
  rw [dye_val,dye_val,dye_val]
  split
  next w =>
    have h₂ : 0 ≤ (g ⟨l,w⟩:ℝ) := by exact_mod_cast (show 0 ≤ g ⟨l,w⟩ from hg _)
    simp only [Pi.sub_apply,Pi.sup_apply,Rat.cast_max,Rat.cast_sub,
      ← mul_add,max_eq_right h₂]
    congr 1
    grind
  · rw [add_zero]

lemma dye_budget (hr : r ≤ 1)
    (ht : 0 ≤ a) (h : ∀ i, f i - g i ≤ a) (h' : ∀ i, g i - f i ≤ a) :
    Below ((dye s r (f-g)).val + (dye s r (g-f)).val) (a:ℝ) := by
  have atMost {x y : s → ℚ} (hh : ∀ i, x i - y i ≤ a) (l : E.G) :
      (dye s r (x-y)).val l ≤ (a:ℝ) := by
    have hz : (0:ℝ) ≤ a := by exact_mod_cast ht
    rw [dye_val]
    split
    next w =>
      exact (mul_le_of_le_one_left (le_max_left ..) (show r.val ≤ 1 from hr)).trans
        (max_le hz (Rat.cast_le.mpr (hh _)))
    exact hz
  intro l
  rw [Pi.add_apply]
  rcases dye_two r f g l with z|z
  · rw [z,zero_add]; exact atMost h' l
  · rw [z,add_zero]; exact atMost h l

end Harbater.Window
