module
public import Tame.FlexAllMasks
public import Tame.FlexWitnessRoot

@[expose] public section

/-! Proposition on simultaneous comparison with arbitrary array length,
arbitrary positive tolerance, and any sufficiently accurate packet.
The scale multiplier is uniform even in the array length. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits Real Filter
namespace Tame.Table
open Packet Aux Tame.Comparison
noncomputable section
variable [TapeTheory] [OpsTheory] [CrossTheory] {t : Table} {sp : Spectator}
  {M : Model (t.script sp)} (T : TensorModel (t.site sp M))
  (hm : targetMenu ≤ M.menu) {C : ℝ} (hC : 1 ≤ C)

def UpperAll (α ε ξ₀ : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (ξ : ℝ), 0 < ξ → ξ ≤ ξ₀ → ∀ s : Packet t ξ,
    ∀ᶠ l : ℕ in atTop, ∀ {p : Reg (s.P N l)} {y : Reg (Positions l)}
      (hp : Disjoint p.bits y.bits) (i j : t.I), i ≠ j → ∀ f, t.Binary i j f →
      ∀ h : ℝ, 0 < h →
        let z := family T t.g hp i j f α h
        Simultaneous cadd z.B z.T z.D z.S N ε

open Precision
include hm hC in
theorem simultaneous_arbitrary [Precision] (happ : T.Approx (bill (t.script sp) C)) :
    UpperAll T (multiplierFlex C * t.height) eps (toleranceFlex ^ 4 / 100) := by
  intro N _ ξ _ hξ s
  let α := multiplierFlex C * t.height
  have he := tolerance_posFlex
  have ha := mul_pos (multiplier_posFlex hC) t.height_pos
  have hd := t.depth_posFlex hC
  filter_upwards [eventually_gt_atTop 0,eventually_small N s α,
    s.beta_small N he,correction_small he] with l hl hs hb he₂
  intro p y hp i j _ f hf h _
  have hsmall : scaleOf l * (2 * √(log 2 + ξ * entropy l)) ≤ toleranceFlex ^ 2 := by
    apply le_trans _ he₂
    have ht := scale_positive hl
    have ho := positions_pos hl
    gcongr
    exact ho.le
  obtain ⟨r,hr⟩ := ready_exists (t.site sp M) (p.prod y hp) ha hd hl hb (t.depth_ratioFlex hC)
  have hl' : GoodLeafFlex hf hp hd M C α := by
    apply leaf_of_masksFlex hf hp T hm (t.depthFlex C) α hC hl ha.le hd hs
    intro ρ hfee
    exact all_masksFlex T hp i j f r ρ hm ha hC hl hf hs hsmall hr hfee
  obtain ⟨d,hd',hq⟩ := tree_witnessFlex hf hp T hd C α hl ha.le hs happ hl'
  apply potential T hp i j f α h hd'
  filter_upwards [hq] with q hw
  exact witness_rootFlex hf hp T α h hd q hl hd' hw

theorem comparison_arbitrary [Tensorization.{3}] [InitialTheory] (ε : ℝ) (he : 0 < ε) :
    ∃ (c ξ₀ : ℝ) (sp : Spectator), 0 < c ∧ 0 < ξ₀ ∧ ∀ t : Table,
      ∃ M : Requested (t.script sp) targetMenu, ∃ T : TensorModel (t.site sp M.val),
        UpperAll T (c * t.height) ε ξ₀ := by
  obtain ⟨cfg,rfl⟩ := Precision.choose ε he
  obtain ⟨C,sp,hC,h⟩ := site_exists
  have hε := tolerance_posFlex
  refine ⟨multiplierFlex C,toleranceFlex ^ 4 / 100,sp,multiplier_posFlex hC,
    by positivity,fun t => ?_⟩
  obtain ⟨M,T,hT⟩ := h t
  exact ⟨M,T,simultaneous_arbitrary T M.property hC hT⟩

end
end Tame.Table
