module
public import Tame.FlexUpper
public import Tame.JointComparison
public import Tame.LowerLimit

@[expose] public section

/-! One choice of site supplies both comparisons with the quantifiers
of the manuscript, before imposing any numerical tolerance. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
namespace Tame

def FreeComparison [TapeTheory] [OpsTheory] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (c ξ₀ : ℝ) (sp : Spectator), 0 < c ∧ 0 < ξ₀ ∧ ∀ t : Table,
    ∃ M : Requested (t.script sp) targetMenu, ∃ T : TensorModel (t.site sp M.val),
      Coincidence T ∧ Table.UpperAll T (c * t.height) ε ξ₀

theorem free_parameters [TapeTheory] [OpsTheory] [CrossTheory] [Tensorization.{3}]
    [InitialTheory] : FreeComparison := by
  intro ε he
  obtain ⟨c,ξ₀,sp,hc,hξ,h⟩ := Table.comparison_arbitrary ε he
  refine ⟨c,ξ₀,sp,hc,hξ,fun t => ?_⟩
  obtain ⟨M,T,hT⟩ := h t
  exact ⟨M,T,Column.exact_columns T,hT⟩

theorem geometry_of_free [TapeTheory] [OpsTheory] (h : FreeComparison) :
    ∃ c : ℝ, GeometricInput c := by
  obtain ⟨c,ξ,sp,hc,hξ,hh⟩ := h (1/1000) (by norm_num)
  refine ⟨c,hc,fun t => ?_⟩
  obtain ⟨M,T,he,hu⟩ := hh t
  obtain ⟨s⟩ := Table.packet_exists t hξ
  have : NeZero Comparison.steps := ⟨by decide⟩
  exact ⟨_,_,T,he,ξ,hξ,s,hu Comparison.steps ξ hξ le_rfl s⟩

theorem auxiliary_of_free [TapeTheory] [OpsTheory] (h : FreeComparison) :
    ∃ C : ℝ, 0 ≤ C ∧ AuxiliaryEstimate.{0,0} C := by
  obtain ⟨_,hh⟩ := geometry_of_free h
  exact ⟨_,le_max_of_le_left (by norm_num),
    auxiliary_of_tables (tables_of_comparisons (comparisons_of_geometry hh))⟩

end Tame
