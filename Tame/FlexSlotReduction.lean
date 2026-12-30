module
public import Tame.FlexLeafAssembly
public import Tame.FlexGoodReport

@[expose] public section

/-! A single choice of masks at a given slot suffices for every later
digit width and auxiliary prime. The budget inequality is used only
for the selected ordinary slot. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR Real Filter
namespace Tame.Table
open Packet Aux Comparison
noncomputable section
open Tame.Precision
variable [Precision]
variable [TapeTheory] [OpsTheory] {t : Table} {sp : Spectator} {i j : t.I}
  {f : Mask t.H} (hf : t.Binary i j f)
  {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {p : Reg (s.P N l)} {y : Reg (Positions l)} (hp : Disjoint p.bits y.bits)
  {M : Model (t.script sp)} (T : TensorModel (t.site sp M))
  (hm : targetMenu ≤ M.menu) (ρ : ℚ) (P α : ℝ)

def FundedMasksFlex : Prop :=
  let u := t.site sp M
  let z := activeSlot hm ρ
  let E := fun a b => binaryEvent sp hp a b hf
  ∃ (R : M.toFS.Dose t.p) (cash : ℝ)
    (A : (M.slot z).obj.Cut) (B : Fin N → (M.slot z).obj.Cut),
    Close u ρ R.Q (tuple u t.g (p.prod y hp) α) cash ∧
    (∀ a σ, R.Fixed (move hp i j f a σ)) ∧
    M.Mask z A ∧ (∀ a, M.Mask z (B a)) ∧
    scale ρ * (12/1000) ≤ pair (indic A) (pushF (M.realize z) (minusTest (u := u) y)) ∧
    R.cost z A + scale ρ ≤ P * scale ρ / (100*bank) ∧
    (∀ a, R.cost z (B a) + scale ρ ≤ P * scale ρ / (100*bank)) ∧
    ∀ a b, (E a b).gap R z P A (B a) ≤ (t.script sp).g * (P * scale ρ / (100*bank))

variable [CrossTheory]

include T in
theorem leaf_of_masksFlex [NeZero N] {C : ℝ} (hC : 1 ≤ C) (hl : 0 < l) (ha : 0 ≤ α)
    (hP : 0 < P) (hsmall : α * scaleOf l * (2 * √(s.bStar N)) ≤ 1/1000)
    (hall : ∀ ρ, M.fee (.ordinary (actSlot ρ)) ≤ 21 * C * scale ρ →
      FundedMasksFlex hf hp hm ρ P α) :
    GoodLeafFlex hf hp hP M C α := by
  let u := t.site sp M
  intro r hr d hd hn q hq
  change bill (t.script sp) C r (M.budget targetMenu) ≤ 21 at hr
  rw [bill_eq,div_le_iff₀ (mul_pos (zero_lt_one.trans_le hC) (scale_pos r)),← mul_assoc] at hr
  obtain ⟨R,c,A,B,hnear,hfix,hA,hB,hgain,hcost,hcost',hgap⟩ := hall r hr
  let E := fun a b => binaryEvent sp hp a b hf
  refine report_witnessFlex E R (activeSlot hm r) A B hA hB
    (fun a _ v => hfix a (t.embEquiv.symm v)) (scale_pos r) hP
    (actSlot_width r) (actSlot_nu_bounds r).2 _ _ (minus_lives M y) (minus_zero (u := u) y)
    (Close.price u r _ _ _ hnear) ?_ hcost hcost' hgap hd hn hq
  have hs := Close.sum u r _ _ _ hnear _ (minus_zero (u := u) y) (minus_unit (u := u) hl y)
    (fun v => entry_pair T t.g hp α hl ha v hsmall)
  exact le_trans (by ring_nf;exact le_rfl) (add_le_add hs hgain)

end
end Tame.Table
