module
public import Tame.ModelInputs
public import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Construction
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Complete
public import OAI.NumberTheory.ShaFiniteness.Via.Complete

@[expose] public section

/-! The concrete operations, including all prices and the propagation theorem. -/
open OAI.NumberTheory.ShaFiniteness
namespace Tame

theorem closed_cabinet : CabinetPortalTheory := cabinetPortalTheory

theorem closed_rebuild : @RebuildTheory tapeTheory :=
  @rebuildTheory tapeTheory closed_cabinet

theorem closed_ops : @OpsTheory tapeTheory inferInstance :=
  ops_of_rebuild closed_rebuild

theorem closed_cross : @CrossTheory tapeTheory inferInstance :=
  cross_of_operations closed_ops

end Tame
