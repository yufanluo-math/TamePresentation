module
public import Tame.ShiftIncrement
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical

@[expose] public section

/-! A quantitative estimate for the image of a midpoint. The large
common energy cancels before any norm inequality is applied. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame
noncomputable section
variable {L M : Type 1} [RankLat L] [RankLat M] {r : L → M}

theorem grade_defect (h : Grade 1 r) (v a q : F L) {β : ℝ}
    (ho : cadd (pushF r q) (pushF r a) = 0) (he : -β ≤ pair v q + pair v a) :
    dist (pushF r (cadd v a)) (cadd (pushF r v) (pushF r a)) ≤ √(2*β) := by
  apply Real.le_sqrt_of_sq_le
  have ht := chord_defect (f := pushF r) h.toPush.dist_push_sq_le v a halfTime
  have hp := h.le_pair_push (Y := F M) v q
  have hv := h.size_push_sq (Y := F M) v
  have ha := h.size_push_sq (Y := F M) a
  have hs := pair_super (pushF r v) (pushF r q) (pushF r a)
  rw [ho,pair_zero_right] at hs
  rw [dist_sq_eq v a,dist_sq_eq (pushF r v) (pushF r a)] at ht
  unfold pushF
  rw [cadd_eq,cadd_eq,h.toPush.push_dil,dist_dil (by norm_num : (0:ℝ) ≤ 2),mul_pow]
  unfold pushF at ht hs
  rw [coe_halfTime] at ht
  linarith only [he,hp,hv,ha,hs,ht]

theorem grade_compare (h : Grade 1 r) (v a a' q : F L) {β z : ℝ}
    (ho : cadd (pushF r q) (pushF r a) = 0)
    (ho' : cadd (pushF r q) (pushF r a') = 0)
    (he : -β ≤ pair v q + pair v a) (he' : -β ≤ pair v q + pair v a')
    (hd : dist (pushF r a) (pushF r a') ≤ z) :
    dist (pushF r (cadd v a)) (pushF r (cadd v a')) ≤ 2 * √(2*β) + z := by
  have h1 := grade_defect h v a q ho he
  have h2 := grade_defect h v a' q ho' he'
  rw [dist_comm] at h2
  have hm := dist_cadd_le (pushF r v) (pushF r a) (pushF r v) (pushF r a')
  rw [dist_self,zero_add] at hm
  exact (dist_triangle _ _ _).trans ((add_le_add h1
    ((dist_triangle _ _ _).trans (add_le_add (hm.trans hd) h2))).trans_eq (by ring))

end
end Tame
