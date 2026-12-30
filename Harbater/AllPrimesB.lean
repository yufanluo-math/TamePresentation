module
public import Harbater.AllPrimes
public import Harbater.Presentation

@[expose] public noncomputable section
namespace Harbater.Article
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Tame NumberField NumberField.InfinitePlace Relations
open ProfiniteGrp.ProfiniteCompletion

variable (K : Type) [Field K] [NumberField K]
variable (S : Finset (Prime K))

abbrev r := relationNumber K S.toLeft

/-- Use the actual profinite completion of the free group and a closed
normal closure. The set whose minimum is taken contains all presentations
on a minimal number of generators. -/
theorem relation_minimum :
    IsLeast {m : ℕ |
      ∃ π : completion (GrpCat.of (FreeGroup (Fin (d K S)))) →* group K S,
        Continuous π ∧ Function.Surjective π ∧
          ∃ a : Fin m → completion (GrpCat.of (FreeGroup (Fin (d K S)))),
            (Subgroup.normalClosure (Set.range a)).topologicalClosure = π.ker}
      (r K S) :=
  ⟨relation_spec K S.toLeft,fun _ h => relation_min K S.toLeft h⟩

/-- Integer subtraction, so the lower bound is substantive. -/
theorem theorem_B :
    Presents (group K S) (d K S) (r K S) ∧
      0 ≤ (r K S : ℤ) - d K S ∧
      (r K S : ℤ) - d K S ≤
        if 0 < nrRealPlaces K ∨ 2 ≤ (rationalSupport S.toLeft).card then
          (nrRealPlaces K : ℤ) + nrComplexPlaces K - 1
        else (nrRealPlaces K : ℤ) + nrComplexPlaces K := by
  obtain ⟨pr,l,u⟩ := Relations.theorem_B K S.toLeft
  have a : 1 ≤ nrRealPlaces K + nrComplexPlaces K := archNumber_pos K
  refine ⟨pr,?_,?_⟩
  · exact sub_nonneg.mpr (Int.ofNat_le.mpr l)
  unfold r d
  split_ifs at u ⊢ <;> omega

#print axioms relation_minimum
#print axioms theorem_B
#check @theorem_B

end Harbater.Article
