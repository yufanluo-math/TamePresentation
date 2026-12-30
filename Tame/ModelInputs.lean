module
public import OAI.NumberTheory.ShaFiniteness.Tape.Proof
public import OAI.NumberTheory.ShaFiniteness.Tensor.Theorem
public import OAI.NumberTheory.ShaFiniteness.Cross.Proof
public import OAI.NumberTheory.ShaFiniteness.Ops.Proof
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Initial.Theory

@[expose] public section

/-! Instantiate the tape and tensor operations. The only premise in the
last two declarations is the precise reconstruction or operations theorem. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
namespace Tame

theorem closed_tape : TapeTheory := tapeTheory

theorem closed_tensor : Tensorization.{3} := tensorization

theorem closed_flags : FlagTheory.{1} := inferInstance

theorem ops_of_rebuild (h : @RebuildTheory tapeTheory) :
    @OpsTheory tapeTheory inferInstance :=
  @opsTheory inferInstance tapeTheory h

theorem cross_of_operations (h : @OpsTheory tapeTheory inferInstance) :
    @CrossTheory tapeTheory inferInstance := by
  have := tapeTheory
  have := h
  exact crossTheory

end Tame
