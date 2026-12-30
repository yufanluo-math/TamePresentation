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

variable {F G : ℝ → Mask R k m D} {d t : ℝ}

def bias (d t : ℝ) := max 0 (2*t-1-2*d)

lemma bias_nn (d t) : 0 ≤ bias d t := le_max_left _ _

lemma bias_le (hd : 0 ≤ d) (ht : t ≤ 1) : bias d t ≤ 1 :=
  max_le zero_le_one (by linarith)

lemma offset_level (u : Shade G) (d t : ℝ) :
    ((u.score.shift (1+2*d)).scale (1/2)).level t = u.score.level (bias d t) := by
  rw [Score.level_scale _ (by norm_num : (0:ℝ) < 1/2),Score.level_shift,
    show t/(1/2)-(1+2*d) = 2*t-1-2*d by ring]
  unfold bias
  rcases le_total (2*t-1-2*d) 0 with h | h
  · rw [max_eq_left h,u.zero _ h,u.zero 0 le_rfl]
  · rw [max_eq_right h]

lemma blend (hf : LimitRead F) (hg : LimitRead G) (hd : 0 ≤ d) :
    LimitRead (fun t => F t ⊓ G (bias d t)) := by
  let L := fun a => F a ⊓ G (bias d a)
  intro t ht ht'
  apply le_antisymm
  · exact le_iInf fun e => e.cover t ht ht'
  apply _root_.le_inf
  · rw [hf _ ht ht']
    refine le_iInf fun u => ?_
    let a : Shade L := ⟨u.score,u.reads,u.zero,
      fun t ht ht' => inf_le_of_left_le (u.cover t ht ht')⟩
    exact iInf_le (fun z : Shade L => z.score.level t) a
  · rw [hg _ (bias_nn d t) (bias_le hd ht')]
    refine le_iInf fun u => ?_
    let v : Shade L := {
      score := (u.score.shift (1+2*d)).scale (1/2)
      reads := (u.reads.shift _).scale _
      zero := by
        intro b hb
        rw [offset_level,show bias d b = 0 by unfold bias; exact max_eq_left (by linarith)]
        exact u.zero 0 le_rfl
      cover := by
        intro b hb hb'
        rw [offset_level]
        exact inf_le_of_right_le (u.cover _ (bias_nn _ _) (bias_le hd hb')) }
    exact (iInf_le (fun z : Shade L => z.score.level t) v).trans_eq (offset_level u _ _)

#print axioms blend

end Harbater.Window
