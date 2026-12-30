module
public import Tame.SharpColumns
public import Tame.FromCoincidence

@[expose] public section

/-! Both comparisons for one common test family. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
namespace Tame

theorem column_coincidence [TapeTheory] [OpsTheory] : ColumnCoincidence :=
  fun _ _ _ T => Column.exact_columns T

section
variable [TapeTheory] [OpsTheory] [CrossTheory] [Tensorization.{3}] [InitialTheory]

theorem joint_comparison : ∃ c : ℝ, 0 < c ∧ TwoComparisons.{1} c := by
  obtain ⟨c,hc⟩ := geometry_of_coincidence column_coincidence
  exact ⟨c,hc.1,comparisons_of_geometry hc⟩

theorem cocycles_uniform : ∃ C : ℝ, 0 ≤ C ∧ CocycleEstimate.{0,0} C := by
  obtain ⟨c,_,hc⟩ := joint_comparison
  have h : 0 ≤ max 2 (1 + 500 * c) := le_max_of_le_left (by norm_num)
  exact ⟨_,mul_nonneg (by norm_num) h, cocycle_of_auxiliary h
    (auxiliary_of_tables (tables_of_comparisons hc))⟩

universe v

theorem rank_with_crowns (ps : PaganoShusterman.{0,0}) :
    ∃ C : ℝ, 0 ≤ C ∧ RankEstimate.{v} C := by
  obtain ⟨C,hC,h⟩ := cocycles_uniform
  exact ⟨C,hC,rank_estimate_universe (rank_estimate_of_cocycle ps hC h)⟩

theorem tame_with_crowns (ps : PaganoShusterman.{0,0})
    (K : Type v) [Field K] [NumberField K] (S : Finset (PrimePlace K)) :
    TopologicallyFG (Gtame K S) := tame_of_coincidence ps column_coincidence K S

end
end Tame
