module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slots

@[expose] public noncomputable section
namespace Harbater.Window
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.SharedCat BSD.P2
variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L]
  {w : RectModel L} {D : Pole × Pole} {r : ℝ}

/-- In the interval below the rectangle D, subdivision in both axes
can be taken simultaneously. This also allows runs of unequal depths. -/
lemma subdivision (h : w.HasLawBelow r D) (top : w D = ⊤) (s t : TickRun) :
    (⨅ i, ⨅ j, w.test D (s.tick i) (t.tick j)) = w.testOn D s.pole t.pole := by
  apply le_antisymm
  · refine h.le_testOn_runs (by rw [top]; exact le_top) s t (fun i j => ?_)
    exact (iInf_le _ i).trans (iInf_le _ j)
  · apply le_iInf₂
    intro i j
    have hl := h.testOn_sup_left s.nonneg (s.tick i).nonneg t.nonneg
    have hr := h.testOn_sup_right (s.tick i).nonneg t.nonneg (t.tick j).nonneg
    rw [sup_eq_left.mpr (s.tick_le i)] at hl
    rw [sup_eq_left.mpr (t.tick_le j)] at hr
    exact (inf_eq_left.mp hl.symm).trans (inf_eq_left.mp hr.symm)

#print axioms subdivision

end Harbater.Window
