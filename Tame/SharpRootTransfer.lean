module
public import Tame.SharpRootLeg
public import Tame.SharpRegretSlice

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FixedPacking.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Tune} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)


/-- Transfer the root to the leg measures. The discrepancy is absorbed
by the tangent charge. There is no loss proportional to the fixed time. -/
def rootFee (x : r.Tan) := r.h x - θ p * r.P n none 1 x
def legRoot (x : r.Tan) := 𝔼 i, r.Z n (some i) 1 x

lemma rootFee_sub : Submod (r.rootFee n) := by
  have h := r.shock_sub n one_pos (D.probe_cap none) (X := fun _ => 0) (fun _ => capped_zero)
  unfold rootFee
  simpa [P] using h

lemma slice_rank (I : Seg r.Tan) (x) :
    (I.graded x).d (r.ν none) = (I.slice x).d (r.ν none) := by
  have g := (r.ν none).add I.fst (x ⊓ I.snd)
  rw [inf_left_comm, inf_eq_left.mpr I.fst_le_snd] at g
  change r.ν none (I.fst ⊔ _) - r.ν none I.fst = r.ν none (x ⊓ I.snd) - r.ν none (x ⊓ I.fst)
  linarith

lemma legRoot_lower (z) (I : Seg r.Tan) (h : I.snd ≤ r.strike n none z) :
    z * I.d (r.ν none) ≤ I.d (r.legRoot n) := by
  have a : I.d (r.legRoot n) = 𝔼 i, I.d (r.Z n (some i) 1) :=
    (Finset.expect_sub_distrib ..).symm
  rw [a, ← d_avg, Finset.mul_expect]
  refine avg_le fun i => ?_
  have m := r.Ztail_mono n (some i) one_pos z I.fst_le_snd
  rw [← r.Zsigned_eq n _ one_pos z h, ← r.Zsigned_eq n _ one_pos z (I.fst_le_snd.trans h)] at m
  unfold Seg.d
  linarith

lemma transfer_cell (j x) :
    0 ≤ ((r.pane n j).slice x).d (r.rootFee n) +
      θ p * ((r.pane n j).slice x).d (r.legRoot n) := by
  let I := (r.pane n j).graded x
  refine le_trans ?_ (add_le_add_left ((r.pane n j).graded_d x (r.rootFee_sub n)) _)
  have root : I.d (r.P n none 1) - D.score j * I.d (r.ν none) ≤ 0 :=
    (r.tail_dominates n none one_pos (D.score j) I).trans
      (((r.pane n j).d_mono (r.tail_mono n none one_pos _) ((r.pane n j).graded_le x)).trans_eq
        (r.pane_root_tail n one_pos j))
  have nn : 0 ≤ I.d r.h :=
    sub_nonneg.mpr ((r.h_wall n j.castSucc).trans_le (r.h_nn _))
  have leg := r.legRoot_lower n (D.score j) ((r.pane n j).slice x)
    (inf_le_right.trans_eq (r.pane_snd n j))
  rw [← r.slice_rank] at leg
  have eq : I.d (r.rootFee n) = I.d r.h - θ p * I.d (r.P n none 1) := by
    unfold Seg.d rootFee
    ring
  rw [eq]
  have := θ_pos p
  linear_combination nn + θ p * root + θ p * leg

lemma root_transfer (x) :
    θ p * r.P n none 1 x ≤ r.h x + θ p * r.legRoot n x := by
  have h := Finset.sum_nonneg (s := Finset.univ) (fun j _ => r.transfer_cell n j x)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_slice, sum_slice] at h
  have e : r.legRoot n ⊥ = 0 := by simp [legRoot]
  simp only [e, rootFee, h_bot, P_bot, mul_zero, sub_zero] at h
  linarith

end OAI.NumberTheory.ShaFiniteness.FixedPacking.Frame
