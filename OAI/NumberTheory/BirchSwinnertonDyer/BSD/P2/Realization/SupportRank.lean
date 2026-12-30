/- Adapted for Lean 4.36.0 by the TamePresentation project. See THIRD-PARTY.md. -/
module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Contract.ContractAccess
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-!
## Rank closure for tame rational supports; cost closure for real support
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory
open P3.Vol
open Filter Topology

variable (R : Realization) (S : Set ℝ)

theorem realSupport_closed :
    IsClosed {f : R.W.arch ⟶ R.W.arch | End.coeEnd f ∈ R.realSupport S} := by
    simp only [Contract.eq_realSupport]
    exact (Digits.hut_closed _).preimage (show Isometry (End.coeEnd (X := R.W.arch)) from fun _ _ => rfl).continuous


theorem paletteΛ_closed : (R.W.logRank R.W_dim).Closed (R.paletteΛ S : Set R.Λ) := by
    change (R.W.logRank R.W_dim).Closed (R.Λsupport S : Set R.Λ)
    rw [Contract.eq_Λsupport]
    exact R.program.rank_closed S

/-- `Rank.Closed` in rank `R.rankA` (definitionally). -/
theorem palette_closed : (R.W.logRankA R.W_dim).Closed (R.palette S : Set R.A) := by
  intro f s hs ht
  refine R.toΛ_mem_Λsupport.mp ?_
  refine R.paletteΛ_closed S (x := R.W.toΛ f) (fun n => R.W.toΛ (s n))
    (fun n => R.toΛ_mem_Λsupport.mpr (hs n)) ?_
  simp_rw [← map_sub, Lat.logRank_scalar]
  simp only [Lat.logRankA_scalar] at ht
  exact ht

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
