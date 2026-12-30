module
public import Tame.Approximate
public import Tame.Repeat
public import Tame.JointEntropy
public import Tame.RateLimit

@[expose] public section

/-! The entropy inequality of Section 3 for the OpenAI meter. -/

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real

namespace Tame.Rounding
open Info

variable {Ω A B X : Type*} [Flags X] {m : Meter X}
    {x : Ω → A} {y : Ω → B}

theorem log_fun (A : Type*) (n : ℕ) :
    log (Nat.card (Fin n → A)) = n * log (Nat.card A) := by
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, log_pow]

theorem entropy_distance [Fintype A] [Fintype B] (ht : m.Tensor)
    (r : Reg Ω) (hx : Balanced (fun w => x (r w))) (hy : Balanced (fun w => y (r w))) :
    dist (m.read (fun w => x (r w))) (m.read (fun w => y (r w))) ≤
      √(rate X * (entropy (mass (joint x y)) - log (Nat.card A))) +
      √(rate X * (entropy (mass (joint x y)) - log (Nat.card B))) := by
  have hΩ := r.finite
  have neΩ : Nonempty Ω := ⟨r default⟩
  have ux : Uniform x := r.balanced.fiber_card (f := x) hx
  have uy : Uniform y := r.balanced.fiber_card (f := y) hy
  have hx₀ := entropy_marginal ux (joint x y) Prod.fst (fun _ => rfl)
  have hy₀ := entropy_marginal uy (joint x y) Prod.snd (fun _ => rfl)
  apply close_rate
  intro R hR
  obtain ⟨t,ht₀,ht₁,hρ,hρ'⟩ := mgf_small (mass_nn _) (mass_sum _) hR
  have hr : 0 ≤ R := (log_nonneg (by exact_mod_cast hx.card_pos)).trans (hx₀.trans hR.le)
  obtain ⟨a,ha⟩ := hx.card_pow_two
  obtain ⟨b,hb⟩ := hy.card_pow_two
  apply of_blocks rate_nonneg hρ hρ'
  intro n hn
  obtain ⟨k,hk,hu⟩ := dyadic_rate hr n
  obtain ⟨q,hq,hq',he⟩ := copy_distance m ht r hx hy n
  obtain ⟨z,hz,hx',hy'⟩ := rounded q (uniform_copies ux n) (uniform_copies uy n) k
    (power_divisor ha n ((mul_le_mul_of_nonneg_left (hx₀.trans hR.le)
      (Nat.cast_nonneg n)).trans hk))
    (power_divisor hb n ((mul_le_mul_of_nonneg_left (hy₀.trans hR.le)
      (Nat.cast_nonneg n)).trans hk))
    (discard_copies x y n (by positivity) hk ht₀.le ht₁)
  have h := (dist_triangle_right (m.read (fun w => copies x n (q w)))
    (m.read (fun w => copies y n (q w))) (m.read z)).trans
      (add_le_add (near_le ht hq hz hx') (near_le ht hq' hz hy'))
  have hd := congrArg Real.sqrt he
  rw [sqrt_sq dist_nonneg, sqrt_mul (Nat.cast_nonneg n), sqrt_sq dist_nonneg] at hd
  rw [hd, Nat.card_fin, log_fun, log_fun] at h
  exact ⟨_,hu,h⟩

end Tame.Rounding
