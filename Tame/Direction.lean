module
public import OAI.NumberTheory.HeckeWeil.AR.Flat
public import Tame.Comparison
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

/-! The direction inequality with an explicit one-sided remainder.
Only cone identities and the Lipschitz estimate for pairings are needed. -/
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace Tame
noncomputable section

variable {X : Type*} [Cone X]

def increment (B U S : X) (h : ℝ) : ℝ :=
  pair B (cadd (dil h U) S) - pair B (dil h U)

theorem pair_super (x y z : X) : pair x y + pair x z ≤ pair x (cadd y z) := by
  rw [pair_comm x, pair_comm x, pair_comm x]
  exact pair_cadd _ _ _

theorem increment_mono (B U S : X) : Monotone (increment B U S) := by
  intro a b hab
  unfold increment
  rcases le_total a 0 with h|h
  · rw [dil_nonpos h,zero_cadd,pair_zero_right,sub_zero]
    linarith [pair_super B (dil b U) S]
  have hh := sub_nonneg.mpr hab
  have he : dil b U = cadd (dil (b-a) U) (dil a U) := by
    rw [← dil_add hh h,sub_add_cancel]
  rw [he, (rotates_dil U S _ _).assoc,
    pair_comm B (cadd (dil (b-a) U) (dil a U)), (rotates_dil U B _ _),
    pair_comm (dil (b-a) U), pair_comm (dil a U)]
  linarith [pair_super B (dil (b-a) U) (cadd (dil a U) S)]

theorem increment_bound (B U S : X) (h : ℝ) :
    |increment B U S h| ≤ size B * size S := by
  simpa [increment] using abs_pair_sub_right B (cadd (dil h U) S) (dil h U)

theorem direction_cost {u v s h b : ℝ} (hh : 0 < h) (hb : 0 ≤ b)
    (he : v^2 = (h*u)^2 + s^2) :
    b * u * v ≤ h * (b * u^2) + b * s^2 / (2*h) := by
  have hl : (u*v - h*u^2)*(2*h) ≤ s^2 := by linarith [sq_nonneg (v-h*u)]
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left hl hb using 1
  ring

theorem direction_finite (B U S : X) (ho : pair U S = 0)
    {b h : ℝ} (hb : 0 ≤ b) (hh : 0 < h) :
    pair (cadd (dil b U) B) S - b * size S^2 / (2*h) ≤ increment B U S h := by
  let C := cadd (dil b U) B
  let V := cadd (dil h U) S
  have he : size V^2 = (h * size U)^2 + size S^2 := by
    simp [V,size_sq_cadd,size_dil hh.le,pair_dil_left hh.le,ho]
  have hd := (abs_le.mp (abs_pair_sub_left C B V)).2
  have hdist : dist C B = b * size U := by rw [show C = _ from rfl,dist_cadd_right,size_dil hb]
  rw [hdist] at hd
  have hs : pair C (dil h U) + pair C S ≤ pair C V := pair_super _ _ _
  have hpair : pair C (dil h U) = h * (b * size U^2) + pair B (dil h U) := by
    dsimp [C]
    rw [(rotates_dil U B h b).cycle,pair_dil_right hh.le (dil b U),pair_dil_left hb,pair_self]
  rw [hpair] at hs
  change pair C S - _ ≤ pair B V - _
  linarith only [hs,hd,direction_cost hh hb he]

theorem direction (B U S : X) (ho : pair U S = 0) {b : ℝ} (hb : 0 ≤ b) :
    ∃ L : ℝ, Tendsto (increment B U S) atTop (𝓝 L) ∧ pair (cadd (dil b U) B) S ≤ L := by
  have ht := tendsto_atTop_ciSup (increment_mono B U S)
    ⟨size B * size S,fun _ ⟨h,he⟩ => he ▸ (abs_le.mp (increment_bound B U S h)).2⟩
  refine ⟨_,ht,?_⟩
  have hz := tendsto_const_nhds (x := pair (cadd (dil b U) B) S) |>.sub
    (tendsto_const_nhds (x := b * size S^2) |>.div_atTop
      (tendsto_id.atTop_mul_const (by norm_num : (0:ℝ) < 2)))
  rw [sub_zero] at hz
  apply le_of_tendsto_of_tendsto hz ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
  simpa only [id_eq,mul_comm h 2] using direction_finite B U S ho hb hh

end
end Tame
