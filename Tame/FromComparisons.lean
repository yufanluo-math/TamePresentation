module
public import Tame.SectionOne
public import Tame.Table
public import Tame.TestFamily

@[expose] public section

/-! A target for the geometric part of the proof, at exactly the two
fixed numerical parameters used in the finite estimate. -/

namespace Tame
open Comparison

universe v u

/-- For each finite table we must construct the lower and upper
comparisons on one family. The single c precedes all the arithmetic
and group data. This is a proof obligation, not a literature input. -/
def TwoComparisons (c : ℝ) : Prop :=
  ∀ t : Table, ∃ (X : Type v) (_ : Dist X) (add : X → X → X) (r : ℝ), r ≤ 1/1000 ∧
    ∀ δ : ℝ, 0 < δ → ∃ f : Family X,
      -(c * t.height) * t.θ - r ≤ f.slope + δ ∧ f.Good add

theorem tables_of_comparisons {c : ℝ} (h : TwoComparisons.{v} c) :
    TableBound c := by
  intro t
  obtain ⟨X, _, add, r, hr, hw⟩ := h t
  exact Family.close_comparison hr hw

theorem finite_of_comparisons {c : ℝ} (ps : PaganoShusterman.{0,0})
    (h : TwoComparisons.{v} c) :
    RankEstimate.{u} (6 * max 2 (1 + 500 * c)) :=
  finite_of_auxiliary ps (le_max_of_le_left (by norm_num))
    (auxiliary_of_tables (tables_of_comparisons h))

theorem tame_of_comparisons {c : ℝ} (ps : PaganoShusterman.{0,0})
    (h : TwoComparisons.{v} c) (K : Type u) [Field K] [NumberField K]
    (S : Finset (PrimePlace K)) : TopologicallyFG (Gtame K S) :=
  tame_of_auxiliary ps (le_max_of_le_left (by norm_num))
    (auxiliary_of_tables (tables_of_comparisons h)) K S

end Tame
