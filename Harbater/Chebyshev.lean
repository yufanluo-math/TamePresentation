module
public import Harbater.Chinese
public import Mathlib.NumberTheory.Chebyshev

@[expose] public noncomputable section
namespace Harbater
open Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Chebyshev Filter
open scoped Nat.Prime

def firstOdd (n : ℕ) := (Nat.primesLE n).erase 2

lemma firstOdd_ok (n : ℕ) : oddPrimes (firstOdd n) := by
  intro p hp
  obtain ⟨hne,h⟩ := Finset.mem_erase.mp hp
  have hp := Nat.prime_of_mem_primesLE h
  exact ⟨hp,lt_of_le_of_ne hp.two_le (Ne.symm hne)⟩

def weight (n : ℕ) : ℝ := ∑ p ∈ firstOdd n, log p

lemma weight_eq {n : ℕ} (hn : 2 ≤ n) : weight n + log 2 = θ n := by
  rw [theta_eq_sum_primesLE_log]
  simpa [weight,firstOdd] using (Finset.sum_erase_add (Nat.primesLE n) (fun p => log (p:ℕ))
    (Nat.mem_primesLE.mpr ⟨hn,Nat.prime_two⟩))

lemma weight_upper (n : ℕ) : weight n ≤ (firstOdd n).card * log n := by
  rw [weight,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro p hp
  exact log_le_log (by exact_mod_cast (firstOdd_ok n p hp).1.pos)
    (Nat.cast_le.mpr (Nat.le_of_mem_primesLE (Finset.mem_erase.mp hp).2))

lemma weight_lower : ∀ᶠ n : ℕ in atTop, log 2 / 2 * (n:ℝ) ≤ weight n := by
  have h : 0 < log 2 := by exact Real.log_pos (by norm_num)
  have h' := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.isLittleO_psi_sub_theta_id.bound (show 0 < log 2 / 4 by positivity))
  filter_upwards [h',eventually_ge_atTop 7] with n hn h7
  simp only [Real.norm_eq_abs,Function.id_def,Pi.sub_apply,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at hn
  have e : 7 ≤ (n:ℝ) := by exact_mod_cast h7
  linarith only [le_trans (le_abs_self _) hn,psi_ge_of_seven_le h7,weight_eq (by omega : 2 ≤ n),
    mul_le_mul_of_nonneg_right e h.le,h]

lemma weight_large : Tendsto weight atTop atTop := by
  have h : 0 < log 2 := Real.log_pos (by norm_num)
  exact tendsto_atTop_mono' atTop weight_lower
    ((tendsto_const_mul_atTop_of_pos (show 0 < log 2 / 2 by positivity)).mpr
      tendsto_natCast_atTop_atTop)

#print axioms weight_large

lemma log_comparison : ∀ᶠ n : ℕ in atTop,
    log n ≤ log (weight n) + log (2/log 2) := by
  have h : 0 < log 2 := Real.log_pos (by norm_num)
  filter_upwards [weight_lower,weight_large.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n hn hw hpos
  rw [← log_mul hw.ne' (by positivity)]
  apply log_le_log (by positivity)
  field_simp
  linarith only [hn]

lemma negligible_degree (D ε : ℝ) (hd : 0 ≤ D) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, D * log n ≤ ε/2 * weight n := by
  have h : 0 < log 2 := Real.log_pos (by norm_num)
  let c := ε/2 * (log 2/2)
  have hc : 0 < c := by unfold c; positivity
  have a := tendsto_natCast_atTop_atTop.eventually
    (Real.isLittleO_log_id_atTop.bound (show 0 < c/(D+1) by positivity))
  filter_upwards [a,weight_lower,eventually_ge_atTop 1] with n hn hw h1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,id,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at hn
  have b := (le_abs_self _).trans hn
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at b
  have hnn := log_nonneg (by exact_mod_cast h1 : (1:ℝ) ≤ n)
  have z := mul_le_mul_of_nonneg_left hw (show 0 ≤ ε/2 by positivity)
  unfold c at b
  linarith only [b,hnn,z]

#print axioms negligible_degree

theorem asymptotic_bound (D ε : ℝ) (hd : 0 ≤ D) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, 0 ≤ d → ((firstOdd n).card : ℝ) ≤ d + D →
      (1-ε)*weight n / log (weight n) ≤ d := by
  have hlim := Real.tendsto_log_atTop.comp weight_large
  have hpos : 0 < ε / 2 := by positivity
  filter_upwards [log_comparison,negligible_degree D ε hd he,
    hlim.eventually (eventually_ge_atTop (log (2/log 2) / (ε/2))),
    weight_large.eventually (eventually_gt_atTop 1),eventually_ge_atTop 1]
    with n hn hD hB hx hp
  intro d hdd hkd
  have hposx := Real.log_pos hx
  have hlog : 0 ≤ log n := log_nonneg (by exact_mod_cast hp)
  have hb : log (2/log 2) ≤ log (weight n) * (ε/2) := (div_le_iff₀ hpos).mp hB
  have hln := mul_le_mul_of_nonneg_left (hn.trans (add_le_add_right hb _)) hdd
  have hw := (weight_upper n).trans (mul_le_mul_of_nonneg_right hkd hlog)
  rw [div_le_iff₀ hposx]
  by_contra! h
  have z := mul_lt_mul_of_pos_left h (show 0 < 1+ε/2 by positivity)
  linarith only [z,hw,hln,hD,mul_nonneg (sq_nonneg ε) (zero_le_one.trans hx.le)]

#print axioms asymptotic_bound

end Harbater
