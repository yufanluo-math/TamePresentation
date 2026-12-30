module
public import Tame.BlockSum

@[expose] public section

/-! The sum of the discrepancies of all charged reductions is
estimated by one distance in the overlapping grading. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits
namespace Tame.Aux.Chart
noncomputable section
variable [TapeTheory] [FlagTheory.{1}] {D : Script} {S : FS D} {p : Nat.Primes}
  {R : S.Dose p} {j : S.menu} (C : Chart R j)
  {P d : ℝ} {X Y : S.states} (hx : S.Cheap X) (hy : S.Cheap Y)

theorem graded_sum (X Y : S.states) :
    ∑ k ∈ Finset.range (C.r.g.n+1), dist (C.image X k) (C.image Y k) ≤
      2 * dist ((C.r.g.grade C.x).slice X) ((C.r.g.grade C.x).slice Y) := by
  rw [Grading.slice_dist,Fin.sum_univ_succ,← mul_assoc,show 2*(1/2:ℝ) = 1 by norm_num,one_mul]
  apply le_add_of_nonneg_of_le dist_nonneg
  rw [← Fin.sum_univ_eq_sum_range]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by
    change dist _ _ = dist (C.W (i.val+1+1) ⊔ (X ⊓ C.W (i.val+1-1)))
      (C.W (i.val+1+1) ⊔ (Y ⊓ C.W (i.val+1-1)))
    rw [Nat.add_sub_cancel]
    rfl)

include hx hy in
theorem charged_dist (hp : 0 ≤ P) (hs : C.Wide P) :
    ∑ w, dist (C.after w P X) (C.after w P Y) ≤
      D.g * (P * j.val.width * (2 * dist ((C.r.g.grade C.x).slice X)
        ((C.r.g.grade C.x).slice Y)) + 6 * S.ordinary j) := by
  obtain ⟨d,hd⟩ := exists_long R j P
  apply sum_le_of_av_le
  simp_rw [dist_eq_d1,d1_eq]
  rw [av_add]
  refine (add_le_add (C.directed hx hy hp hd hs) (C.directed hy hx hp hd hs)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (C.graded_sum X Y) (mul_nonneg hp j.val.width_pos.le)
  simp_rw [dist_eq_d1,d1_eq,Finset.sum_add_distrib] at hh
  linarith only [hh]

end
end Tame.Aux.Chart
