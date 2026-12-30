module
public import Tame.Pay
public import Tame.MedianCost

@[expose] public section

/-! The actual masks satisfy the cost and signal requirements with
room to spare. The prime and the root discriminant are both included
in the height used here. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Table
open Packet Aux
noncomputable section
variable {t : Table}

theorem height_rd : rootLog t.L ≤ t.height := by
  have h : (1 : ℝ) ≤ (t.p.val : ℝ) := by exact_mod_cast t.p.property.pos
  exact le_add_of_nonneg_left (add_nonneg zero_le_one (log_nonneg h))

theorem height_log : log (t.p.val : ℝ) ≤ t.height :=
  (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (rootLog_nonneg _))

theorem height_pos : 0 < t.height := zero_lt_one.trans_le t.height_ge_one

variable [TapeTheory] [OpsTheory] {sp : Spectator} {M : Model (t.script sp)}
  {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {p : Reg (s.P N l)} {y : Reg (Positions l)} (hp : Disjoint p.bits y.bits)
  (T : TensorModel (t.site sp M)) (hm : targetMenu ≤ M.menu) (ρ : ℚ)
  {α b C : ℝ} (R : M.toFS.Dose t.p)

theorem cheap_median (M : Model (t.script sp)) (y : Reg (Positions l)) :
    M.Cheap (median (t.site sp M) y) :=
  M.mem_cheapLattice.mp (minus_lives M y 0)

omit [OpsTheory] in
theorem pair_realize [FlagTheory.{1}] {D : Script} (S : FS D) (j : S.menu)
    (X : S.states) (z : S.State) :
    pair (indic (S.realize j X)) (pushF (S.realize j) z) = j.val.width * pair (indic X) z := by
  have h := (S.embed_realize j).pair_push (Y := F (S.slot j).obj.Cut) (indic X) z
  rw [indic,(S.embed_realize j).toPush.push_ind] at h
  exact h

theorem real_signal (hl : 0 < l) (y : Reg (Positions l)) :
    let j := activeSlot hm ρ
    let u := t.site sp M
    scale ρ * (12/1000) ≤ pair (indic (M.realize j (median u y)))
      (pushF (M.realize j) (minusTest (u := u) y)) := by
  intro j u
  refine le_trans ?_ (pair_realize M.toFS j (median u y) (minusTest (u := u) y)).ge
  change _ ≤ (actSlot ρ).width * pair (indic (median u y)) _
  rw [actSlot_width,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [signal (u := u) (y := y) hl]) (scale_pos ρ).le

include T hp in
theorem mask_cost [NeZero N] (ha : 0 ≤ α)
    (hsmall : α * scaleOf l * (2 * √(s.bStar N)) ≤ 1/1000)
    (he : Close (t.site sp M) ρ R.Q (tuple (t.site sp M) t.g (p.prod y hp) α) b)
    (hC : 1 ≤ C) (hfee : M.fee (.ordinary (actSlot ρ)) ≤ 21 * C * scale ρ)
    (g : (t.script sp).Br → Gate) (h : ∀ σ, R.Fixed (g σ)) :
    let j := activeSlot hm ρ
    R.cost j (routed M.toFS j g (median (t.site sp M) y)) + scale ρ ≤
      (21*C+8) * t.height * scale ρ := by
  intro j
  let X : M.states := median (t.site sp M) y
  have hs := scale_pos ρ
  have hx := cheap_median M y
  obtain ⟨hv,hq⟩ := median_cost T t.g hp ha ρ R.Q b he hsmall
  have hc := pay j g R hx rfl (actSlot_nu_bounds ρ).2 h hs.le hv hq
  have ho : M.ordinary j ≤ 21 * C * scale ρ := (M.fee_ordinary j).symm.trans_le hfee
  have hl : len (routed M.toFS j g X) ≤ scale ρ := by
    rw [(routed_embed M.toFS j g).len_eq]
    have hx' : len X ≤ 1 := (len_le_total X).trans_eq (t.site sp M).total_one
    refine (mul_le_of_le_one_right j.val.width_pos.le hx').trans ?_
    change (actSlot _).width ≤ _
    rw [actSlot_width]
    linarith only [hs]
  have hm' := mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 6))
    t.height_rd (rootLog_nonneg _) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left t.height_ge_one (show 0 ≤ 21*C+2 by linarith only [hC])) hs.le
  change R.cost j (routed M.toFS j g X) ≤ M.ordinary j +
    6 * len (routed M.toFS j g X) * rootLog t.L + scale ρ at hc
  linarith only [hc,ho,hm',h₁]

end
end Tame.Table
