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

def fibre (g : E.G) (w : Place E) : Finset E.G :=
  Finset.univ.filter (fun h => h • w = g • w)

lemma own_fibre (g : E.G) (w : Place E) : g ∈ fibre g w := Finset.mem_filter.mpr
  ⟨Finset.mem_univ _,rfl⟩

lemma fibre_eq (g : E.G) (w : Place E) (l : fibre g w) : l.val • w = g • w :=
  (Finset.mem_filter.mp l.prop).2

lemma off_fibre (g : E.G) (w : Place E) (r t : Cut ℝ) :
    Separate (palette (fibre g w)ᶜ r).val (fleck g t).val w := by
  intro l z hl hz
  rw [palette_val] at hl
  rw [fleck_val] at hz
  have e : z = g := by by_contra h; exact hz (ite_eq_right h)
  subst z
  intro h
  have mem : l ∈ fibre g w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  exact hl (ite_eq_right (Finset.notMem_compl.mpr mem))

lemma pal_compl (s : Finset E.G) (r : Cut ℝ) : palette sᶜ r + palette s r = solid E r := by
  rw [← palette_full]
  exact Finset.sum_compl_add_sum _ _

def Avoid (E : Level) (n : ℕ) (i j : Bool) (W : Place E → Cut Pole) : Prop :=
  ∀ (w : Place E) {c d : Paint E}, Two c.val d.val → Below (c.val+d.val) 1 →
    Separate c.val d.val w → FrameRule (paint i j n c) (paint i j n d) (bar i (W w) 1)

lemma avoid (hn : 0 < n) (adm : Funded E S n) (hij : i ≠ j) :
    Avoid E n i j (except S hn) :=
  fun _w {_ _} he hb sep => omitted_rule hn adm hij he hb sep

lemma fill_others {W : Place E → Cut Pole} (avo : Avoid E n i j W) (w : Place E)
    (g : E.G) (space : Spacious D' i j E n) (hr : r+t ≤ 1)
    (up : D ≤ D') (hu : picture D + (bar i (W w) 1).val = picture D') :
    push ((R.pairSheet k m).incl up) (dest R k m D i j n (fibre g w) g r t) ≤
      focus R k m D' (ribbon i j n E r) ⊔ focus R k m D' (strip i j n g (r+t)) := by
  let A := fibre g w
  have h : g ∉ Aᶜ := Finset.notMem_compl.mpr (own_fibre g w)
  have hr' : r ≤ 1 := le_trans (le_add_of_nonneg_right (show (0:Cut ℝ) ≤ t from bot_le)) hr
  have ht' : t ≤ 1 := le_trans (le_add_of_nonneg_left (show (0:Cut ℝ) ≤ r from bot_le)) hr
  have rule := avo w (separate_fleck _ _ h r t) (bound_fleck g _ h hr' ht') (off_fibre g w r t)
  have e : palette Aᶜ r + fleck g t + palette A r = palette Finset.univ r + fleck g t := by
    rw [palette_full,← pal_compl A]; ac_rfl
  have cap := total_cap Finset.univ g hr
  rw [← e] at cap
  have z := focus_guard (R := R) (k := k) (m := m) rule (space _ cap)
  rw [pal_compl] at z
  rw [dest,push_sup,focus_up up hu,focus_up up hu]
  apply sup_le
  · apply z.trans
    apply sup_le_sup le_rfl
    apply focus_anti
    apply paint_mono
    change fleck g (r+t) ≤ _
    rw [map_add,add_comm]
    refine add_le_add le_rfl ?_
    intro l
    rw [fleck_val,palette_val]
    by_cases y : l = g
    · subst l; simp [A,own_fibre]
    rw [ite_eq_right y]
    split <;> [exact r.prop;exact le_rfl]
  · exact le_sup_of_le_right (focus_anti (le_add_of_nonneg_right bot_le))

#print axioms fill_others

end Harbater.Window
