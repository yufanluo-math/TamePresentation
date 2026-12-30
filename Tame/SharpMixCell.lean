/- The slicing argument adapts OpenAI Math, ShaFiniteness/Thermal/Regret/{Slice,Cell},
   Apache-2.0, revision 25d68c071b48 (see verification/OPENAI-LICENSE).
   Here we keep a single endpoint leg throughout the slice. -/
module
public import Tame.SharpMixSub
public import Tame.SharpRegretCell

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FixedPacking.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Tune} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)


lemma pane_Ztail (l) (j : D.Slot) :
    (r.pane n j).d (r.Ztail n l 1 (D.score j)) = 0 := by
  change r.Ztail n l 1 _ (r.gate n (D.wall j.succ)) -
    r.Ztail n l 1 _ (r.gate n (D.wall j.castSucc)) = _
  rw [r.Ztail_gate n l one_pos _ (D.wall_mem _) (D.reads_wall l _),
    r.Ztail_gate n l one_pos _ (D.wall_mem _) (D.reads_wall l _),
    ← mul_sub, ← Read.sub]
  apply mul_eq_zero_of_right
  refine (Read.congr _ ?_).trans (D.law l).zero
  intro w
  rw [← sub_mul, D.stripe_diff, Input.R]
  split
  · rename_i h
    simp [h]
  · rw [zero_mul]

variable (i : ι)

lemma sum_pane_prices (z) :
    ∑ j, ρ p * (r.pane n j).d (r.tail n (some i) 1 (D.localZ 1 z j)) =
      r.priceAt i z := by
  simp_rw [r.pane_tail n one_pos]
  unfold priceAt
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm, ← Read.sum, ← Read.mul]
  congr 1
  refine Read.congr _ fun w => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), mul_max_of_nonneg _ _ (ρ_pos p).le,
    mul_sub, D.localZ_eq, mul_zero, Input.switch, Input.R]
  ring_nf

lemma d_miss (z) (I : Seg r.Tan) :
    I.d (r.miss n i z) =
      (N ι / ρ p) * I.d r.h - ρ p * I.d (r.P n (some i) 1) -
      θ p * I.d (r.Z n (some i) 1) + z * I.d (r.ν (some i)) := by
  unfold Seg.d miss blend
  ring

variable [Nonempty ι]

lemma miss_cell (j z x) :
    0 ≤ ((r.pane n j).slice x).d (r.miss n i z) +
      ρ p * (r.pane n j).d (r.tail n (some i) 1 (D.localZ 1 z j)) := by
  let I := (r.pane n j).graded x
  refine le_trans ?_ (add_le_add_left ((r.pane n j).graded_d x (r.miss_sub n i z)) _)
  have root : I.d (r.Z n (some i) 1) - D.score j * I.d (r.ν (some i)) ≤ 0 :=
    (r.Ztail_dominates n (some i) one_pos (D.score j) I).trans
      (((r.pane n j).d_mono (r.Ztail_mono n (some i) one_pos _) ((r.pane n j).graded_le x)).trans_eq
        (r.pane_Ztail n (some i) j))
  have leg := (r.tail_dominates n (some i) one_pos (D.localZ 1 z j) I).trans
    ((r.pane n j).d_mono (r.tail_mono n (some i) one_pos _) ((r.pane n j).graded_le x))
  have nn : 0 ≤ I.d r.h :=
    sub_nonneg.mpr ((r.h_wall n j.castSucc).trans_le (r.h_nn _))
  rw [d_miss]
  have := ρ_pos p
  have := θ_pos p
  have := N_pos ι
  linear_combination (N ι / ρ p) * nn + θ p * root + ρ p * leg +
    I.d (r.ν (some i)) * D.localZ_eq 1 z j

lemma miss_nn (z x) : 0 ≤ r.miss n i z x := by
  have h := Finset.sum_nonneg (s := Finset.univ) (fun j _ => r.miss_cell n i j z x)
  rwa [Finset.sum_add_distrib, sum_slice, miss_bot, sum_pane_prices, sub_add_cancel] at h

end OAI.NumberTheory.ShaFiniteness.FixedPacking.Frame

