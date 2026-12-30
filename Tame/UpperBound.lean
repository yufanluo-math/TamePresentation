module
public import Tame.AllMasks

@[expose] public section

/-! Uniform simultaneous comparison for the actual family.
Only the explicitly named external arithmetic typeclasses occur.
No hypothesis on templates, lifts, or good leaves is made here. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits Real Filter
namespace Tame.Table
open Packet Aux Tame.Comparison
noncomputable section
variable [TapeTheory] [OpsTheory] [CrossTheory] {t : Table} {sp : Spectator}
  {M : Model (t.script sp)} (T : TensorModel (t.site sp M))
  (hm : targetMenu ≤ M.menu) {C : ℝ} (hC : 1 ≤ C)

include T hm hC in
theorem good_leaves : GoodLeaves M C (multiplier C * t.height) := by
  let α := multiplier C * t.height
  let ξ := tolerance ^ 4 / 100
  have he := tolerance_pos
  have hξ : 0 < ξ := by unfold ξ; positivity
  have ha := mul_pos (multiplier_pos hC) t.height_pos
  have hd := t.depth_pos hC
  obtain ⟨s⟩ := packet_exists t hξ
  refine ⟨ξ,hξ,s,_,hd,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_small steps s α,
    s.beta_small steps he,correction_small he] with l hl hs hb he₂
  intro p y hp i j _ f hf
  have : NeZero steps := ⟨by decide⟩
  obtain ⟨r,hr⟩ := ready_exists (t.site sp M) (p.prod y hp) ha hd hl hb (t.depth_ratio hC)
  apply leaf_of_masks hf hp T hm (t.depth C) α hC hl ha.le hd hs
  intro ρ hfee
  exact all_masks T hp i j f r ρ hm ha hC hl hf hs he₂ hr hfee

include hm hC in
theorem simultaneous_upper (happ : T.Approx (bill (t.script sp) C)) :
    UpperFor T (multiplier C * t.height) :=
  upper_of_leaves T C _ (mul_pos (multiplier_pos hC) t.height_pos) happ (good_leaves T hm hC)

theorem upper_exists [Tensorization.{3}] [InitialTheory] :
    ∃ (c : ℝ) (sp : Spectator), 0 < c ∧ ∀ t : Table,
      ∃ M : Requested (t.script sp) targetMenu, ∃ T : TensorModel (t.site sp M.val),
        UpperFor T (c * t.height) := by
  obtain ⟨C,sp,hC,h⟩ := site_exists
  refine ⟨multiplier C,sp,multiplier_pos hC,fun t => ?_⟩
  obtain ⟨M,T,hT⟩ := h t
  exact ⟨M,T,simultaneous_upper T M.property hC hT⟩

end
end Tame.Table
