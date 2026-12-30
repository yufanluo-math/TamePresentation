module
public import Harbater.Approx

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

variable {F G H : ℝ → Mask R k m D} {X Y Z : Mask R k m D}

def Inherits (X Y Z : Mask R k m D) : Prop :=
  ∀ V, Visible R k m V → X ≤ V → Y ≤ V → Z ≤ V

lemma Shade.sum_left (f : Shade F) (g : Shade G) : F 1 ≤ (f.score+g.score).level 1 := by
  refine le_trans ?_ (Score.inf_le_level_add (a := 1) (b := 0) (by norm_num))
  rw [g.zero 0 le_rfl,inf_top_eq]
  exact f.cover _ zero_le_one le_rfl

lemma Shade.sum_right (f : Shade F) (g : Shade G) : G 1 ≤ (f.score+g.score).level 1 := by
  refine le_trans ?_ (Score.inf_le_level_add (a := 0) (b := 1) (by norm_num))
  rw [f.zero 0 le_rfl,top_inf_eq]
  exact g.cover _ zero_le_one le_rfl

variable [R.World] (hb : R.b = 1) (hm : 1 < m)
include hb hm

lemma split_sum (hf : LimitRead F) (hg : LimitRead G)
    (h : ∀ V, Visible R k m V →
      (∃ (f : Shade F) (g : Shade G), V = (f.score+g.score).level 1) → Z ≤ V)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : Z ≤ F t ⊔ G (1-t) := by
  apply hg.suffices_sup (by linarith) (by linarith)
  intro g
  rw [sup_comm]
  apply hf.suffices_sup ht ht'
  intro f
  rw [sup_comm]
  exact (h _ (visible R k m hb hm D (f.reads.add g.reads) _) ⟨f,g,rfl⟩).trans
    (Score.level_add_le_sup (by linarith))

lemma simple (hf : LimitRead F) (hg : LimitRead G)
    (hx : X ≤ F 1) (hy : Y ≤ G 1) (h : Inherits X Y Z)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : Z ≤ F t ⊔ G (1-t) := by
  apply split_sum hb hm hf hg _ ht ht'
  rintro _ hr ⟨f,g,rfl⟩
  exact h _ hr (hx.trans (f.sum_left g)) (hy.trans (f.sum_right g))

lemma sharp_split (hf : LimitRead F) (hg : LimitRead G)
    (hx : ∀ t : ℚ, 0 < t → t < 1 → X ≤ F t ⊔ G (1-(t:ℝ)))
    (hy : Y ≤ G 1) (h : Inherits X Y Z)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : Z ≤ F t ⊔ G (1-t) := by
  apply split_sum hb hm hf hg _ ht ht'
  rintro _ hr ⟨f,g,rfl⟩
  refine h _ hr ?_ (hy.trans (f.sum_right g))
  rw [Score.le_level_add_iff]
  intro a b hab
  by_cases ha : a ≤ 0
  · rw [f.zero a ha,top_sup_eq]; exact le_top
  by_cases hb' : b ≤ 0
  · rw [g.zero b hb',sup_top_eq]; exact le_top
  obtain ⟨q,l,r⟩ := exists_rat_btwn (show a < 1-b by linarith)
  have qp : (0:ℝ) < q := by linarith
  have qu : (q:ℝ) < 1 := by linarith
  exact (hx q (by exact_mod_cast qp) (by exact_mod_cast qu)).trans (sup_le_sup
    ((f.cover _ qp.le qu.le).trans (f.score.antitone l.le))
    ((g.cover _ (by linarith : (0:ℝ) ≤ 1-q) (by linarith)).trans
      (g.score.antitone (by linarith))))

#print axioms simple
#print axioms sharp_split

end Harbater.Window
