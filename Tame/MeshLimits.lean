module
public import Tame.CutComparison

@[expose] public section

/-! Selection of the dimension before either the model-dependent
cutoffs or the finite tree. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology
namespace Tame.Table.Packet
open Tame.Polar Tame.Dyadic
noncomputable section
variable {t : Table} {ξ ε : ℝ} (s : Packet t ξ) (N : ℕ)

theorem scale_positive {l : ℕ} (hl : 0 < l) : 0 < scaleOf l :=
  inv_pos.mpr (sqrt_pos.mpr (positions_pos hl))

theorem beta_limit : Tendsto (fun l => s.beta N l / entropy l) atTop (𝓝 0) := by
  let b := s.bStar N
  have h := (tendsto_const_nhds (x := b)).div_atTop entropy_top
  have h' := ((h.const_add 1).div_atTop entropy_top).const_mul b
  have hm := h.add h'.sqrt
  rw [mul_zero,sqrt_zero,add_zero] at hm
  apply hm.congr'
  filter_upwards [eventually_gt_atTop 0] with l hl
  have he : 0 < entropy l := positions_pos hl
  change b / entropy l + √(b * ((1 + b / entropy l) / entropy l)) =
    (b + √(b * (entropy l + b))) / entropy l
  have e : b * ((1 + b / entropy l) / entropy l) =
      b * (entropy l + b) / (entropy l)^2 := by field_simp
  rw [e,sqrt_div' _ (sq_nonneg _),sqrt_sq he.le,add_div]

theorem beta_small (he : 0 < ε) :
    ∀ᶠ l in atTop, scaleOf l * (2*√(2*s.beta N l)) ≤ ε ^ 2 / 2 := by
  have h := ((s.beta_limit N).const_mul 2).sqrt.const_mul 2
  rw [mul_zero,sqrt_zero,mul_zero] at h
  filter_upwards [h.eventually_le_const (show (0:ℝ) < ε ^ 2 / 2 by positivity),
    eventually_gt_atTop 0] with l hh hl
  have e : 0 ≤ entropy l := (positions_pos hl).le
  change 2 * √(2 * (s.beta N l / entropy l)) ≤ _ at hh
  rw [← mul_div_assoc,sqrt_div' _ e] at hh
  unfold scaleOf
  exact (by ring : (√(entropy l))⁻¹ * (2 * √(2 * s.beta N l)) =
    2 * (√(2 * s.beta N l) / √(entropy l))).trans_le hh

theorem correction_small (he : 0 < ε) :
    ∀ᶠ l in atTop, scaleOf l * (2*√(log 2 + (ε ^ 4 / 100) * entropy l)) ≤ ε ^ 2 := by
  let b := ε ^ 4 / 100
  have h := (((tendsto_const_nhds (x := log 2)).div_atTop entropy_top).add_const b).sqrt.const_mul 2
  rw [zero_add] at h
  have ht : 2 * √b < ε ^ 2 := by
    have h' : √b ≤ ε ^ 2 / 10 := sqrt_le_iff.mpr ⟨by positivity,by unfold b; exact le_of_eq (by ring)⟩
    linarith only [h',sq_pos_of_pos he]
  filter_upwards [h.eventually_le_const ht,eventually_gt_atTop 0] with l hh hl
  have e : 0 < entropy l := positions_pos hl
  change 2 * √(log 2 / entropy l + b) ≤ _ at hh
  rw [show log 2 / entropy l + b = (log 2 + b * entropy l) / entropy l by
    rw [add_div,mul_div_cancel_right₀ _ e.ne'],sqrt_div' _ e.le] at hh
  change (√(entropy l))⁻¹ * (2 * √(log 2 + b * entropy l)) ≤ _
  exact (by ring : (√(entropy l))⁻¹ * (2 * √(log 2 + b * entropy l)) =
    2 * (√(log 2 + b * entropy l) / √(entropy l))).trans_le hh

end
end Tame.Table.Packet
