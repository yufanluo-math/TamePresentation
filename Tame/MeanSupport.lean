module
public import Tame.TensorRead

@[expose] public section

/-! Polarization of a diagonally normalized mean. The square estimate
avoids any division by a norm that might be zero. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Finset
namespace Tame
namespace Polar
noncomputable section
variable {V X : Type*} [Fintype V] {w : V → ℝ}

structure Weights (w : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ w v
  total : ∑ v, w v = 1

theorem Weights.uniform (hw : Weights w) {a : V → ℝ} {b : ℝ} (h : ∀ v, a v ≤ b) :
    ∑ v, w v * a v ≤ b := by
  calc
    _ ≤ ∑ v, w v * b := sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (hw.nonneg v)
    _ = b := by rw [← sum_mul,hw.total,one_mul]

theorem Weights.sq (hw : Weights w) (a : V → ℝ) :
    (∑ v, w v * a v)^2 ≤ ∑ v, w v * (a v)^2 := by
  let c := ∑ v, w v * a v
  have hl : 0 ≤ ∑ v, (w v * (a v)^2 - 2*c*(w v * a v) + w v * c^2) := by
    apply sum_nonneg
    intro v _
    convert mul_nonneg (hw.nonneg v) (sq_nonneg (a v-c)) using 1
    ring
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hw.total] at hl
  change 0 ≤ _ - 2*c*c + 1*c^2 at hl
  change c^2 ≤ _
  linarith

theorem slope {a b c : ℝ} (h : ∀ r : ℝ, 0 < r → 2*r*(a-b) ≤ c) : a ≤ b := by
  by_contra! hab
  have hp := sub_pos.mpr hab
  have he := h ((|c|+1)/(a-b)) (by positivity)
  rw [mul_assoc,div_mul_cancel₀ _ hp.ne'] at he
  linarith [le_abs_self c,abs_nonneg c]

variable [Flags X] {m : Meter X} {phi : (V → X) → X}

theorem support (hw : Weights w) (H : Ops.PriceLaw w m phi) (x : V → X)
    {A : Set ℕ} {u : X} (hu : m.Ch A u) :
    ∑ v, w v * pair (x v) u ≤ pair (phi x) u := by
  apply slope (c := ∑ v, w v * size (x v)^2 - size (phi x)^2)
  intro r hr
  have hl := H.lip x (fun _ => dil r u)
  have hdiag : phi (fun _ => dil r u) = dil r u := by
    obtain ⟨c,_,hc⟩ := hu.dil r
    rw [← hc]
    exact H.diag _
  rw [hdiag] at hl
  have hs := le_trans (pow_le_pow_left₀ dist_nonneg hl 2) (hw.sq (fun v => dist (x v) (dil r u)))
  have hi (v : V) : w v * dist (x v) (dil r u)^2 = w v * size (x v)^2 +
      w v * size (dil r u)^2 - 2*r*(w v * pair (x v) u) := by
    rw [dist_sq_eq, pair_dil_right hr.le]
    ring
  simp_rw [hi] at hs
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,hw.total,
    dist_sq_eq, pair_dil_right hr.le] at hs
  linarith

theorem exact_pair (hw : Weights w) (H : Ops.PriceLaw w m phi) (x : V → X)
    {A : Set ℕ} {u v : X} (hu : m.Ch A u) (hv : m.Ch A v)
    (hc : cadd u v = 0) (hx : ∀ i, pair (x i) v = -pair (x i) u) :
    pair (phi x) u = ∑ i, w i * pair (x i) u ∧ pair (phi x) v = -pair (phi x) u := by
  have ha := support hw H x hu
  have hb := support hw H x hv
  have h' := pair_super (phi x) u v
  rw [hc,pair_zero_right] at h'
  simp_rw [hx,mul_neg,sum_neg_distrib] at hb
  constructor <;> linarith

end
end Polar
end Tame
