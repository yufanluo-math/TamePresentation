module
public import Tame.Comparison

@[expose] public section

/-! Numerical closure of the two comparisons at the parameters in Section 5. -/

namespace Tame.Comparison
open Real

abbrev steps : ℕ := 1000000

/-- A single set of tests. The metric and addition can be those of
a space of filtrations, which need not be a vector space. -/
structure Family (X : Type*) where
  T : ℕ → X
  D : ℕ → X
  S : X
  B : X → ℝ

namespace Family

variable {X : Type*} [Dist X]
noncomputable def slope (f : Family X) : ℝ :=
  (f.B (f.T steps) - f.B (f.T 0)) / steps

def Good (add : X → X → X) (f : Family X) : Prop :=
  (∀ a < steps, add (f.D a) f.S = f.T a) ∧
    dist (f.T steps) (f.T 0) ≤ √(steps : ℝ) ∧
    Simultaneous add f.B f.T f.D f.S steps (1/1000)

theorem slope_le {add : X → X → X} {f : Family X} (hf : Good add f) :
    f.slope ≤ -3/1000 := by
  have hs : √(steps : ℝ) = 1000 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos] <;> norm_num [steps]
  refine (upper (N := steps) (by decide) hf.1 hf.2.1 hf.2.2).trans ?_
  rw [hs]
  norm_num [steps]

theorem close_comparison {add : X → X → X} {α θ r : ℝ}
    (hr : r ≤ 1/1000)
    (h : ∀ δ : ℝ, 0 < δ → ∃ f : Family X,
      -α * θ - r ≤ f.slope + δ ∧ Good add f) :
    2/1000 ≤ α * θ := by
  apply combine hr
  intro δ hδ
  obtain ⟨f, hl, hu⟩ := h δ hδ
  exact ⟨f.slope, hl, slope_le hu⟩

end Family
end Tame.Comparison
