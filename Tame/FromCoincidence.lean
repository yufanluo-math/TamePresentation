module
public import Tame.UpperBound

@[expose] public section

/-! Remaining arithmetic and finite-group interfaces, isolated from
the uniform simultaneous comparison established in UpperBound. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
namespace Tame
noncomputable section

def ColumnCoincidence [TapeTheory] [OpsTheory] : Prop :=
  ∀ (sp : Spectator) (t : Table) (M : Requested (t.script sp) targetMenu)
    (T : TensorModel (t.site sp M.val)), Coincidence T

variable [TapeTheory] [OpsTheory] [CrossTheory] [Tensorization.{3}] [InitialTheory]

theorem geometry_of_coincidence (h : ColumnCoincidence) : ∃ c, GeometricInput c := by
  obtain ⟨c,sp,hc,ht⟩ := Table.upper_exists
  refine ⟨c,hc,fun t => ?_⟩
  obtain ⟨M,T,hT⟩ := ht t
  exact ⟨_,_,T,h sp t M T,hT⟩

universe v
theorem tame_of_coincidence (ps : PaganoShusterman.{0,0}) (h : ColumnCoincidence)
    (K : Type v) [Field K] [NumberField K] (S : Finset (PrimePlace K)) :
    TopologicallyFG (Gtame K S) := by
  obtain ⟨_,hg⟩ := geometry_of_coincidence h
  exact tame_of_geometry ps hg K S

end
end Tame
