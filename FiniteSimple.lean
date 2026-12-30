module
public import Tame.SimpleProduct
import TameGroups.Pair
import TameGroups.SchreierProof
import CFSG.Certified.Classification

/-! Both classification consequences, proved for the actual two inputs of the
finite-group lifting argument. No duplicate definitions occur in this module. -/
public section
namespace Tame

theorem twoGenerators : Lifting.SimplePair.{0} :=
  fun S _ _ _ => CFSGCorollary.exists_closure_pair_eq_top S

theorem outerSoluble : Lifting.Schreier.{0} := by
  intro S _ _ _
  exact CFSG.Applications.LeanEval.Schreier.outer_solvable
    (TauCeti.classificationStatement_iff.2 fun G _ _ _ =>
      CFSG.Certified.classification_finite_simple_groups G) S

end Tame

#check @Tame.twoGenerators
#check @Tame.outerSoluble
#print axioms Tame.twoGenerators
#print axioms Tame.outerSoluble
#print axioms CFSG.Certified.classification_finite_simple_groups
#print axioms CFSGCorollary.exists_closure_pair_eq_top
#print axioms CFSG.Applications.LeanEval.Schreier.outer_solvable
#print axioms CFSG.RankThree.PartOne.TCB.schreierFor_inCatalog_holds
