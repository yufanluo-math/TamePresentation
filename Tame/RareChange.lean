module
public import Tame.BinaryCode

@[expose] public section

/-! The entropy cost of changing a permutation only on a rare event. -/

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Rounding
open Info
open scoped Classical

variable {Ω A Y X : Type*} [Flags X] {m : Meter X}

theorem rare_change [Finite A] [Finite Y] (ht : m.Tensor)
    (r : Reg Ω) (x y : Ω → A)
    (hx : Balanced (fun w => x (r w))) (hy : Balanced (fun w => y (r w)))
    (e : Ω → Prop) (z : Ω → Y)
    (outside : ∀ u, ¬e u → y u = x u)
    (decode : ∀ u v, x u = x v → z u = z v → y u = y v)
    {ξ : ℝ} (he : frac e ≤ ξ) :
    dist (m.read (fun w => x (r w))) (m.read (fun w => y (r w))) ≤
      2 * √(rate X * (log 2 + ξ * log (Nat.card Y))) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite Y
  have := r.finite
  let := Fintype.ofFinite Ω
  have : Nonempty Ω := ⟨r default⟩
  have : Nonempty Y := ⟨z (r default)⟩
  have hf : ∀ u v, optional x e z u = optional x e z v →
      joint x y u = joint x y v := by
    intro u v h
    by_cases hu : e u <;> by_cases hv : e v <;>
      simp only [optional, hu, hv, ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, Prod.mk.injEq] at h
    · exact Prod.ext h.1 (decode _ _ h.1 h.2)
    · exact Prod.ext h (by change y u = y v; rw [outside _ hu, outside _ hv, h])
  have h := (entropy_refine _ _ hf).trans (optional_entropy x e z)
  have hl : 0 ≤ log (Nat.card Y) := log_nonneg (by exact_mod_cast Nat.card_pos (α := Y))
  have hi : entropy (mass (joint x y)) - log (Nat.card A) ≤ log 2 + ξ * log (Nat.card Y) := by
    linarith [mul_le_mul_of_nonneg_right he hl]
  rw [two_mul]
  refine (entropy_distance ht r hx hy).trans (add_le_add ?_ ?_) <;>
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left hi rate_nonneg)

end Tame.Rounding
