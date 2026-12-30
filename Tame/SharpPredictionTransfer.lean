/- Adapted from OpenAI Math, ShaFiniteness/Thermal/Prediction/Transfer.lean, Apache-2.0.
   Revision 25d68c071b48. Modified to use the fixed-cardinality parameters
   of Tame.SharpCore. See verification/OPENAI-LICENSE. -/
module
public import Tame.SharpPredictionSignal
public import Tame.SharpScale
public import Tame.SharpPredictionCohere

@[expose] public section

/-!
## Transfer to the prescribed common interpolation time

Read both probes on every leg. The transfer inequality for the root
removes the additive error in the interpolation parameter.
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FixedPacking.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Tune} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ) {c z : ℝ}

lemma voices_lip (hc : 0 < c) (x y) :
    |r.voices n c x - r.voices n c y| ≤ M p * (r.ν none).d1 x y := by
  rw [voices, voices, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  refine (avg_le fun i => r.P_lip n (some i) hc x y).trans_eq ?_
  simp only [← Finset.mul_expect, Val.d1_eq_sub, Finset.expect_sub_distrib, ν_avg]

lemma voices_cap (hc : 0 < c) (x) : |r.voices n c x| ≤ M p := by
  have h := r.voices_lip n hc x ⊥
  rw [voices_bot, sub_zero, Val.d1_of_ge _ bot_le, ν_bot, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (M_pos p).le (r.ν_root_le x))

lemma root_cap (hc : 0 < c) (x) : |r.P n none c x| ≤ M p :=
  (r.P_bound n none hc x).trans (mul_le_of_le_one_right (M_pos p).le (r.ν_root_le x))

lemma charge_le (hc : 0 < c) (hz : z ∈ strip p) (x) :
    r.h x ≤ c * (r.Q n c 1 z x + 3 * M p) := by
  rw [← div_le_iff₀' hc, Q, H, one_mul, one_mul]
  have h := (mul_le_mul_of_nonneg_right hz.1 (r.ν_nn none x)).trans'
    (mul_le_mul_of_nonpos_left (r.ν_root_le x) (neg_nonpos.mpr (mul_pos two_pos (M_pos p)).le))
  have := ρ_pos p
  have := θ_pos p
  linear_combination ρ p * (abs_le.mp (r.voices_cap n hc x)).2 +
    θ p * (abs_le.mp (r.root_cap n hc x)).2 + h + r.call_nn 1 z + M p * ρ_add_θ p

variable [Nonempty ι]

lemma transfer (hc : 0 < c) (hz : z ∈ strip p) (x y) :
    r.penalty n z y ≤
      r.Q n 1 1 z x + 3 * M p * (r.ν none).d1 x y +
      ((N ι / ρ p + 1) * c) * (r.Q n c 1 z y + 3 * M p) := by
  have err : z * (r.ν none y - r.ν none x) ≤ 2 * M p * (r.ν none).d1 x y := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul (abs_le.mpr hz) ((r.ν none).abs_sub_le_d1 x y) (abs_nonneg _)
      (mul_pos two_pos (M_pos p)).le
  rw [penalty_eq, Q, H, div_one, one_mul, one_mul]
  have := N_pos ι
  have := ρ_pos p
  have := θ_pos p
  linear_combination err + r.h_nn x +
    (N ι / ρ p + 1) * r.charge_le n hc hz y + r.root_transfer n y +
    ρ p * (abs_le.mp (r.voices_lip n one_pos x y)).2 +
    θ p * (abs_le.mp (r.P_lip n none one_pos x y)).2 +
    (M p * (r.ν none).d1 x y) * ρ_add_θ p

private def pad (p : Tune) (c : ℝ) := (strip p).indicator (fun _ => c)

omit [FlagTheory] in
private lemma int_pad (p : Tune) (c) : Integrable (pad p c) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)

omit [FlagTheory] in
private lemma pad_eq (p : Tune) (c) : (∫ z, pad p c z) = 4 * M p * c := by
  rw [pad, integral_indicator measurableSet_Icc, strip_const]

lemma transfer_track (hc : 0 < c) (X) {Y} (b : Boxed p Y) :
    (∫ z, r.penalty n z (Y z)) ≤
      r.loss n X 1 1 + 3 * M p * error (r.ν none) X Y +
      ((N ι / ρ p + 1) * c) * (r.loss n Y c 1 + 4*M p * (3 * M p)) := by
  have x := (r.Q_sorts n one_pos one_pos).integrable X
  have y := (r.Q_sorts n hc one_pos).integrable Y
  have d := (int_error (r.ν none) X Y).const_mul (3*M p)
  unfold loss error
  rw [← pad_eq, ← integral_add y (int_pad ..), ← integral_const_mul,
    ← integral_add x d, ← integral_const_mul,
    ← integral_add (x.fun_add d) ((y.fun_add (int_pad ..)).const_mul _)]
  refine integral_mono (r.int_penalty n Y) ((x.fun_add d).fun_add
    ((y.fun_add (int_pad ..)).const_mul _)) ?_
  intro z
  by_cases hz : z ∈ strip p
  · simpa [pad, hz] using r.transfer n hc hz (X z) (Y z)
  · simp only [penalty_out _ _ b hz, Q_out _ _ b hc hz, pad, Set.indicator_of_notMem hz,
      add_zero, mul_zero]
    exact add_nonneg (r.Q_nn n one_pos one_pos ..)
      (mul_nonneg (by have := M_pos p; positivity) ((r.ν none).d1_nonneg ..))

lemma tiny_scale (D : Input p ι L) : (N ι / ρ p + 1) * scale p (steps p) ≤ 1 / p.P^100 := by
  have hn : N ι ≤ p.P := by simpa [N] using D.count_le
  have := p.P_pos
  have := N_pos ι
  have := ρ_pos p
  refine (mul_le_mul (add_le_add_left (div_le_div_of_nonneg_right hn (ρ_pos p).le) _)
    (tiny p) (scale_pos p _).le (by positivity)).trans ?_
  money

lemma penalty_small :
    (∫ z, r.penalty n z (r.predictor n z)) ≤ 1/p.P^46 := by
  have h := r.model_loss n (Nat.zero_le _)
  rw [scale_zero] at h
  have := ρ_pos p
  have := N_pos ι
  have := M_pos p
  have := scale_pos p (steps p)
  have := p.P_pos
  apply (r.transfer_track n (scale_pos p (steps p)) (r.model n 0) (r.model_box n _)).trans
  apply (add_le_add (add_le_add h
    (mul_le_mul_of_nonneg_left (r.cohere n) (by positivity)))
    ((mul_le_mul_of_nonneg_left (add_le_add_left (r.model_loss n le_rfl) _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right
        (tiny_scale D) (by positivity)))).trans
  money

/-- Prediction from a common track, measured in endpoint valuations. -/
theorem prediction :
    (𝔼 i, error (r.ν (some i)) (r.predictor n) (r.signal n i)) ≤ 1/p.P^20 := by
  have ht : 0 < 1/p.P^22 := by money
  refine (r.error_mean n _ ht).trans
    ((add_le_add_right (mul_le_mul_of_nonneg_left (r.penalty_small n) (by positivity)) _).trans ?_)
  money

end OAI.NumberTheory.ShaFiniteness.FixedPacking.Frame
