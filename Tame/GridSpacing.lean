module
public import Tame.RealDose

@[expose] public section

/-! A whole intervening block gives a power taking the old lattice
into its translate of depth P. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
open OAI.NumberTheory.RankCircuits.Square
namespace Tame
noncomputable section

theorem power_depth (ρ : ℚ) (p : Nat.Primes) {P d : ℝ} (hp : 0 ≤ P)
    (h : scale ρ * (5 * (P + log p.val)) ≤ d) : P ≤ (actSlot ρ).lo p d := by
  have hs := scale_pos ρ
  have hq := add_nonneg hp (log_nonneg (show 1 ≤ (p.val:ℝ) by exact_mod_cast p.property.pos))
  have he : exp 0.1 ≤ 5 := by
    have h' := exp_bound_div_one_sub_of_interval (x := 0.1) (by norm_num) (by norm_num)
    exact h'.trans (by norm_num)
  have he' : (actSlot ρ).err p = log p.val := by
    rw [Stamp.err,actSlot_t,actSlot_a,mul_div_cancel_left₀ _ hs.ne']
  rw [Stamp.lo,he',actSlot_a,actSlot_b,le_sub_iff_add_le]
  refine le_min ((le_div_iff₀ hs).mpr ?_) ((le_div_iff₀ (mul_pos hs (exp_pos _))).mpr ?_)
  · linarith only [h,mul_nonneg hs.le hq]
  · linarith only [h,mul_le_mul_of_nonneg_left he (mul_nonneg hs.le hq)]

namespace Refinement
variable (r : Refinement) {c : ℝ} (hc : 0 < c)

theorem bound (k : ℕ) : r.index k ≤ r.mesh.n+1 := by
  rw [index]
  split
  · exact Nat.le_succ_of_le (Nat.mul_le_mul_right _ ‹_›)
  · exact le_rfl

theorem level_index {k : ℕ} (hk : k ≤ r.g.n) :
    r.mesh.atLevel (r.index k) = r.g.atLevel k := by rw [index,ite_eq_left hk,r.level]

theorem spacing {k : ℕ} (hk : k+2 ≤ r.g.n) (i q : Fin ((r.grid hc).n+1))
    (hi : i.val < r.index (k+1)) (hq : q.val = r.index (k+2)) :
    c * r.g.w ≤ r.grid hc q - r.grid hc i := by
  have h := r.mesh.strict.monotone hi.le
  rw [r.level_index (show k+1 ≤ r.g.n by omega)] at h
  rw [r.grid_at,r.grid_at,hq,r.level_index hk,r.g.add (k+1)]
  linarith only [mul_le_mul_of_nonneg_left h hc.le]

end Refinement
end
end Tame
