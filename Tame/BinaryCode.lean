module
public import Tame.CodeEntropy

@[expose] public section

/-! Entropy bounds for ordinary codes and for a rare supplementary letter. -/

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Rounding
open Info
noncomputable section
open scoped Classical

variable {Ω A B C Y : Type*}

def optional (x : Ω → A) (e : Ω → Prop) (y : Ω → Y) (u : Ω) : A ⊕ (A × Y) :=
  if e u then .inr (x u,y u) else .inl (x u)

theorem optional_entropy [Fintype Ω] [Nonempty Ω] [Fintype A] [Fintype Y]
    (x : Ω → A) (e : Ω → Prop) (y : Ω → Y) :
    entropy (mass (optional x e y)) ≤ log (Nat.card A) + log 2 + frac e * log (Nat.card Y) := by
  have : Nonempty A := Nonempty.map x inferInstance
  have : Nonempty Y := Nonempty.map y inferInstance
  let a := (Nat.card A : ℝ)
  let b := (Nat.card Y : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr Nat.card_pos
  have hb : 0 < b := Nat.cast_pos.mpr Nat.card_pos
  have hw : 0 < (Nat.card Ω : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  let q : A ⊕ (A × Y) → ℝ := Sum.elim (fun _ => (a*2)⁻¹) (fun _ => (a*2*b)⁻¹)
  have hq (s) : 0 < q s := by
    cases s <;> simp only [q, Sum.elim_inl, Sum.elim_inr] <;> positivity
  have hs : ∑ s, q s ≤ 1 := by
    rw [Fintype.sum_sum_type]
    simp only [q, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.cast_mul]
    change a * (a*2)⁻¹ + a*b * (a*2*b)⁻¹ ≤ 1
    apply le_of_eq
    field_simp
    ring
  refine (entropy_cross _ q hq hs).trans_eq ?_
  have he (u : Ω) : -log (q (optional x e y u)) =
      log a + log 2 + (if e u then log b else 0) := by
    by_cases hu : e u <;>
      simp only [optional, q, hu, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, log_inv,
        neg_neg, add_zero, log_mul ha.ne' (by norm_num : (2:ℝ) ≠ 0),
        log_mul (by positivity : a*2 ≠ 0) hb.ne']
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, add_div, mul_div_cancel_left₀ _ hw.ne',
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter e).card = Nat.card {x // e x} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hc, mul_div_right_comm]
  rfl

variable {X : Type*} [Flags X] {m : Meter X}

theorem distance_code [Finite A] [Finite B] [Finite C] (ht : m.Tensor)
    (r : Reg Ω) (x : Ω → A) (y : Ω → B)
    (hx : Balanced (fun w => x (r w))) (hy : Balanced (fun w => y (r w)))
    (z : Ω → C) (hz : ∀ u v, z u = z v → x u = x v ∧ y u = y v) :
    dist (m.read (fun w => x (r w))) (m.read (fun w => y (r w))) ≤
      √(rate X * (log (Nat.card C) - log (Nat.card A))) +
      √(rate X * (log (Nat.card C) - log (Nat.card B))) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite C
  have := r.finite
  let := Fintype.ofFinite Ω
  have : Nonempty Ω := ⟨r default⟩
  have he := (entropy_refine z (joint x y) (fun u v h =>
    Prod.ext (hz u v h).1 (hz u v h).2)).trans (entropy_bound z)
  refine (entropy_distance ht r hx hy).trans (add_le_add ?_ ?_) <;>
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_sub_right he _) rate_nonneg)

end
end Tame.Rounding
