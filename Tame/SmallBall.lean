module
public import Tame.LeafSignal
public import OAI.NumberTheory.HeckeWeil.AR.Boolean
public import OAI.NumberTheory.ShaFiniteness.Flags.ScoreOrder
public import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip

@[expose] public section

/-! Use one threshold (zero) on every branch and at every scale.
The density bound is adapted from OpenAI Math, ShaFiniteness/Chi/Opp.lean
(Apache-2.0), with the constant needed at the median. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open Real MeasureTheory ProbabilityTheory Set
namespace Tame
noncomputable section
variable {L : Type 1} [RankLat L] {x : F L}

theorem gaussian_band (h : displ 0 x = gaussianReal 0 1) {a b : ℝ} (hab : a ≤ b) :
    len (cut x a) - len (cut x b) ≤ (b-a)/2 := by
  rw [← tail_displ,← tail_displ,← measureReal_sdiff (Ici_subset_Ici.mpr hab) measurableSet_Ici,
    Ici_sdiff_Ici,h,measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero]
  rw [ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  calc
    _ ≤ ∫ _t in Ico a b, (1/2 : ℝ) := by
      refine integral_mono (integrable_gaussianPDFReal _ _).integrableOn
        (integrable_const _) fun t => ?_
      rw [gaussianPDFReal]
      refine (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans ?_
      rw [← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      apply le_sqrt_of_sq_le
      norm_num
      linarith [Real.two_le_pi]
    _ = (b-a)/2 := by
      rw [setIntegral_const,Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul]
      ring

theorem median_credit (h : displ 0 x = gaussianReal 0 1) (hz : len x = 0)
    (hr : rate (F L) = 1) :
    1/8 ≤ pair (indic (cut x 0)) x := by
  obtain ⟨S,hs,hx,_⟩ := exists_maxFlat_pair x x
  obtain ⟨μ,m⟩ := hs.law zero_le_one
  have := m.finite
  have hi (t : ℝ) : Integrable (fun ω => ω (ind (cut x t))) μ :=
    (m.lp (hs.cut_mem hx t)).integrable (by norm_num)
  have hu : Integrable (fun ω => ω x) μ := (m.lp hx).integrable (by norm_num)
  have hj : Integrable (fun ω => ω (ind (cut x 0)) * ω x) μ :=
    (m.lp (hs.cut_mem hx 0)).integrable_mul (m.lp hx)
  have e : ∀ᵐ ω ∂μ, 1 + ω (ind (cut x (1/2))) - ω (ind (cut x (-1/2))) ≤
      4 * (ω (ind (cut x 0)) * ω x) - 2 * ω x := by
    filter_upwards [m.ae_ind_cut hs hx (1/2),m.ae_ind_cut hs hx (-1/2),
      m.ae_ind_cut hs hx 0] with ω hp hn h0
    rw [hp,hn,h0]
    split_ifs <;> linarith
  have he := integral_mono_ae (((integrable_const 1).add (hi _)).sub (hi _))
    ((hj.const_mul 4).sub (hu.const_mul 2)) e
  simp only [Pi.sub_apply,Pi.add_apply] at he
  rw [integral_sub ((integrable_const 1).fun_add (hi _)) (hi _),
    integral_add (integrable_const _) (hi _),integral_const,m.mass,hr,
    integral_sub (hj.const_mul _) (hu.const_mul _),integral_const_mul,integral_const_mul,
    m.integral (hs.cut_mem hx _),m.integral (hs.cut_mem hx _),m.integral_mul (hs.cut_mem hx _) hx,
    m.integral hx,hz,len_ind,len_ind,smul_eq_mul] at he
  have h0 := gaussian_band h (show (-1:ℝ)/2 ≤ 1/2 by norm_num)
  unfold indic
  linarith only [he,h0]

namespace Table.Packet
open Polar
variable {V F : Type} [Fintype V] {w : V → ℝ} (u : Ops.Site w F) {l : ℕ}
theorem minus_law (hl : 0 < l) (y : Reg (Positions l)) :
    displ 0 (minusTest (u := u) y) = gaussianReal 0 1 := by
  obtain ⟨z,_,he⟩ := (neg_ch u.meter y.bits).dil (scaleOf l)
  have hn := minus_unit (u := u) hl y
  unfold minusTest at hn ⊢
  rw [← he] at hn ⊢
  have h := u.meter.size_eval_sq z
  rw [hn,u.normalized,one_mul,one_pow] at h
  rw [u.meter.law_eval,u.normalized,← h,ENNReal.ofReal_one,one_smul,Real.toNNReal_one]

end Table.Packet
end
end Tame
