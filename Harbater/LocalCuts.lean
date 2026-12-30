module
public import Harbater.Dye
public import Harbater.LocalSplit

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

def Paid (E : Level) (n : ℕ) (i j : Bool) (V : Cut Pole) : Prop :=
  ∀ {c d : Paint E} {t : Cut ℝ}, Two c.val d.val → Below (c.val+d.val) t.val →
    FrameRule (paint i j n c) (paint i j n d) (bar i V t)

lemma fee (hn : 0 < n) (adm : Funded E S n) (hij : i ≠ j) :
    Paid E n i j (well S hn) :=
  fun he hb => left_rule hn adm hij he hb

lemma dye_rule (paid : Paid E n i j V) (hr : r ≤ 1)
    (ht : 0 ≤ a) (h : ∀ i, f i - g i ≤ a) (h' : ∀ i, g i - f i ≤ a) :
    FrameRule (paint i j n (dye s r (f-g))) (paint i j n (dye s r (g-f)))
      (bar i V (clipR a)) := by
  refine paid (dye_two r f g) ?_
  rw [clipR_val (by exact_mod_cast ht : (0:ℝ) ≤ a)]
  exact dye_budget hr ht h h'

lemma clipR_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    clipR ((a+b : ℚ):ℝ) = clipR a + clipR b := by
  apply Subtype.ext
  change _ = (clipR a).val + (clipR b).val
  rw [clipR_val (by positivity),clipR_val (by positivity),clipR_val (by positivity),
    Rat.cast_add]

def planes (R : Realization) [R.World] (k : Bool ↪ ℝ) (m : ℕ) [NeZero m]
    (hij : i ≠ j) (paid : Paid E n i j V) (room : Room D i j E n V)
    (s : Finset E.G) (hr : r ≤ 1) : Cuts s (Mask R k m D) where
  Z f := focus R k m D (paint i j n (dye s r f))
  U t := focus R k m D (bar i V (clipR t))
  antiZ _ _ h := focus_anti (paint_mono (dye_mono r h))
  antiU _ _ h := focus_anti (bar_mono i V (max_le_max le_rfl (Rat.cast_le.mpr h)))
  meet f g hf hg hf' hg' := by
    have u := dye_rule paid hr (f := f) (g := g) (by decide : (0:ℚ) ≤ 1)
      (fun l => (sub_le_self _ (hg l)).trans (hf' l))
      (fun l => (sub_le_self _ (hf l)).trans (hg' l))
    have e := focus_meet (R := R) (k := k) (m := m) (D := D) hij u (dye s r (f ⊓ g))
    rw [dye_join r hf hg,dye_incr hf hg,inf_comm f g,dye_incr hg hf] at e
    exact e.symm
  split f g p t hf hg hf' hg' hp hpt ht h h' := by
    have u := dye_rule paid hr ht h h'
    have hp' : (clipR p).val ≤ 12 := by
      rw [clipR_val (by positivity)]
      exact_mod_cast (show p ≤ 12 by linarith)
    have hcap := dye_cap hr (show f ⊔ g ≤ Harbater.level s 1 from sup_le hf' hg')
    rw [← dye_join r hf hg] at hcap
    have e := focus_split (R := R) (k := k) (m := m) hij room u hcap hp'
    rw [dye_incr hf hg,inf_comm f g,dye_incr hg hf,← clipR_add hp ht,inf_comm g f] at e
    exact e

#print axioms planes

end Harbater.Window
