module
public import Tame.SmallBall

@[expose] public section

/-! Quantitative single-threshold replacement under an arbitrary grade. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open Real MeasureTheory ProbabilityTheory Set
namespace Tame
noncomputable section
variable {L M : Type 1} [RankLat L] [RankLat M]

theorem cut_small {x : F L} (hx : displ 0 x = gaussianReal 0 1) {t : ℝ} (ht : 0 ≤ t) :
    dist (cut x 0) (cut x t) ≤ t/2 := by
  rw [dist_comm,dist_eq_d1,d1_of_le (antitone_cut x ht)]
  simpa only [sub_zero] using gaussian_band hx ht

theorem cut_zero_dist {x y : F L} (hx : displ 0 x = gaussianReal 0 1)
    (hy : displ 0 y = gaussianReal 0 1) (hr : rate (F L) = 1)
    {r : L → M} (h : Grade 1 r) {ε : ℝ} (he : 0 < ε) :
    dist (r (cut x 0)) (r (cut y 0)) ≤ ε + dist (pushF r x) (pushF r y) / ε := by
  let a := pushF r x
  let b := pushF r y
  let D := dist (r (cut x 0)) (r (cut y 0))
  have ha (z : F L) (hz : displ 0 z = gaussianReal 0 1) (t) (ht : 0 ≤ t) :
      dist (r (cut z 0)) (r (cut z t)) ≤ t/2 := by
    have p := h.toPush

    have hh := add_le_add (p.gap_le (cut z 0) (cut z t)) (p.gap_le (cut z t) (cut z 0))
    rw [one_mul,one_mul,← d1_eq,← dist_eq_d1,← d1_eq,← dist_eq_d1] at hh
    exact hh.trans (cut_small hz ht)
  have hi : (∫ _t in Ioc 0 ε, D - ε) ≤ ∫ t in Ioc 0 ε, dist (cut a t) (cut b t) := by
    refine setIntegral_mono_on (integrable_const _)
      (integrable_dist_cut a b).integrableOn measurableSet_Ioc ?_
    intro t ht
    unfold a b pushF
    rw [h.toPush.cut_push,h.toPush.cut_push]
    have k := dist_triangle (r (cut x 0)) (r (cut x t)) (r (cut y 0))
    have j := dist_triangle (r (cut x t)) (r (cut y t)) (r (cut y 0))
    rw [dist_comm (r (cut y t))] at j
    unfold D
    linarith only [k,j,ha x hx t ht.1.le,ha y hy t ht.1.le,ht.2]
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,sub_zero,max_eq_left he.le] at hi
  have hb := hi.trans (setIntegral_le_integral (integrable_dist_cut a b)
    (Filter.Eventually.of_forall fun _ => dist_nonneg))
  rw [integral_dist_cut] at hb
  have hm := hb.trans (d1_le a b)
  rw [h.rate_eq (X := F L) (Y := F M),hr,one_mul,sqrt_one,one_mul,mul_comm] at hm
  exact sub_le_iff_le_add'.mp ((le_div_iff₀ he).mpr hm)

end
end Tame
