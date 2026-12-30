module
public import Tame.LinkedComparison
public import OAI.NumberTheory.ShaFiniteness.Assembly.Guests
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Build
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Construction
public import OAI.NumberTheory.ShaFiniteness.Cross.Proof
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Flags.PodTheory
public import OAI.NumberTheory.ShaFiniteness.Initial.Curtain
public import OAI.NumberTheory.ShaFiniteness.Initial.Launch
public import OAI.NumberTheory.ShaFiniteness.Ops.Proof
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Complete
public import OAI.NumberTheory.ShaFiniteness.Tape.Proof
public import OAI.NumberTheory.ShaFiniteness.Tensor.Theorem
public import OAI.NumberTheory.ShaFiniteness.Via.Complete
public import OAI.NumberTheory.ShaFiniteness.Wear

@[expose] public section

/-! Link the OpenAI arithmetic theorems, including the construction
of the portal and the tensor model, to the two comparisons. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
namespace Tame

theorem closed_initial : @InitialTheory tapeTheory inferInstance := by
  have := tapeTheory
  infer_instance

theorem closed_comparison : @FreeComparison tapeTheory closed_ops :=
  comparison_from_initial closed_initial

theorem arithmetic_auxiliary : ∃ C : ℝ, 0 ≤ C ∧ AuxiliaryEstimate.{0,0} C :=
  @auxiliary_of_free tapeTheory closed_ops closed_comparison

theorem arithmetic_cocycles : ∃ C : ℝ, 0 ≤ C ∧ CocycleEstimate.{0,0} C := by
  obtain ⟨C,hC,h⟩ := arithmetic_auxiliary
  exact ⟨6*C,mul_nonneg (by norm_num) hC,cocycle_of_auxiliary hC h⟩

universe v

theorem rank_from_PS (ps : PaganoShusterman.{0,0}) :
    ∃ C : ℝ, 0 ≤ C ∧ RankEstimate.{v} C := by
  obtain ⟨C,hC,h⟩ := arithmetic_cocycles
  exact ⟨C,hC,rank_estimate_universe (rank_estimate_of_cocycle ps hC h)⟩

theorem tame_from_PS (ps : PaganoShusterman.{0,0})
    (K : Type v) [Field K] [NumberField K] (S : Finset (PrimePlace K)) :
    TopologicallyFG (Gtame K S) := by
  obtain ⟨C,hC,h⟩ := rank_from_PS.{v} ps
  exact tame_of_rank_estimate K S hC h

end Tame
