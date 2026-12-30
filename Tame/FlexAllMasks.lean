module
public import Tame.FlexSlotReduction
public import Tame.FlexObservation

@[expose] public section

/-! Construction of the masks before the auxiliary prime and digit
width are chosen. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits Real
namespace Tame.Table
open Packet Aux Tame.Polar Tame.Switch
noncomputable section
open Tame.Precision
variable [Precision]
variable [TapeTheory] [OpsTheory] {t : Table} {sp : Spectator}
  {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {M : Model (t.script sp)} (T : TensorModel (t.site sp M))
  {p : Reg (s.P N l)} {y : Reg (Positions l)} (hp : Disjoint p.bits y.bits)
  (i j : t.I) (f : Mask t.H) (a : Fin N) (z : M.menu) (r : Refinement)
  {c : ℝ} (hc : 0 < c) (ρ : ℚ)

variable {α C : ℝ} (hm : targetMenu ≤ M.menu)

include T in
theorem all_masksFlex [NeZero N] (ha : 0 < α) (hC : 1 ≤ C) (hl : 0 < l)
    (hf : t.Binary i j f)
    (hsmall : α * scaleOf l * (2 * √(s.bStar N)) ≤ 1/1000)
    (he₂ : scaleOf l * (2 * √(log 2 + ξ * entropy l)) ≤ toleranceFlex ^ 2)
    (hr : Ready (t.site sp M) (p.prod y hp) r α (t.depthFlex C) toleranceFlex)
    (hfee : M.fee (.ordinary (actSlot ρ)) ≤ 21 * C * scale ρ) :
    FundedMasksFlex hf hp hm ρ (t.depthFlex C) α := by
  let z := activeSlot hm ρ
  let hc := mul_pos ha (scale_positive hl)
  let R := dose M (p.prod y hp) r ρ hc
  let X : M.states := median (t.site sp M) y
  let B := fun a => routed M.toFS z (global hp a) X
  have hx : M.Cheap X := cheap_median M y
  obtain ⟨hw,hfine,ht,he₁⟩ := hr
  have he := dose_close M (p.prod y hp) r hc ρ rfl hfine (fun v => ht (t.g v))
  have hcst (g : (t.script sp).Br → Gate) (hg : ∀ σ, R.Fixed (g σ)) :
      R.cost z (routed M.toFS z g X) + scale ρ ≤ t.depthFlex C * scale ρ / (100*bank) :=
    (mask_cost hp T hm ρ R ha.le hsmall he hC hfee g hg).trans (t.cap_costFlex hC ρ)
  refine ⟨R,_,M.realize z X,B,he,?_,mask M.toFS z hx,
    fun a => routed_mask M.toFS z (global hp a) hx,real_signal hm ρ hl y,?_,?_,?_⟩
  · exact fun a σ => dose_moves M r hc ρ hp i j f a σ
  · have h := hcst 1 (fun _ _ => gateAct_one ..)
    rw [routed_id] at h
    exact h
  · exact fun a => hcst (global hp a) (fun σ => dose_global M r hc ρ hp a σ)
  · intro a b
    have hd := (t.depth_posFlex hC).le
    have hs : (chart hp i j f a z r hc ρ).Wide (t.depthFlex C) := by
      apply Chart.active_wide _ (ρ := ρ) rfl hd
      change _ ≤ scale ρ * (α * scaleOf l) * r.g.w
      rw [mul_assoc,hw]
    refine (event_gap T hp i j f a z r hc ρ hd tolerance_posFlex hl hs he₁ he₂ hf b).trans ?_
    have ho : M.ordinary z ≤ 21 * C * scale ρ := (M.fee_ordinary z).symm.trans_le hfee
    apply mul_le_mul_of_nonneg_left _ (t.script sp).g_pos.le
    exact (add_le_add_right (mul_le_mul_of_nonneg_left ho (by norm_num : (0:ℝ) ≤ 6)) _).trans
      (t.cap_gapFlex hC ρ)

end
end Tame.Table
