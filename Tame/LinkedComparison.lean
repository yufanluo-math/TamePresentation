module
public import Tame.FreeParameters
public import Tame.ClosedOperations

@[expose] public section

/-! The only remaining arithmetic premise is the initial model.
It is instantiated by the import of Initial.Launch in ArithmeticComplete. -/
open OAI.NumberTheory.ShaFiniteness
namespace Tame

theorem comparison_from_initial (h : @InitialTheory tapeTheory inferInstance) :
    @FreeComparison tapeTheory closed_ops :=
  @free_parameters tapeTheory closed_ops closed_cross closed_tensor h

end Tame
