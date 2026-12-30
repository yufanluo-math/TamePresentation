module
public import Tame.ActualChart
public import Tame.CorrectedGap

@[expose] public section

/-! The discrepancy requirement on either binary event. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits Real
namespace Tame.Table
open Packet Aux Tame.Polar Tame.Switch
noncomputable section
variable [TapeTheory] [OpsTheory] {t : Table} {sp : Spectator}
  {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {M : Model (t.script sp)} (T : TensorModel (t.site sp M))
  {p : Reg (s.P N l)} {y : Reg (Positions l)} (hp : Disjoint p.bits y.bits)
  (i j : t.I) (f : Mask t.H) (a : Fin N) (z : M.menu) (r : Refinement)
  {c : ℝ} (hc : 0 < c) (ρ : ℚ)

include T in
theorem coded_first (w : FinEmb (t.script sp).K t.p) :
    let u := t.site sp M
    let X : M.states := median u y
    routed M.toFS z (coding hp i j f a (t.embEquiv.symm w)) X =
      M.realize z (M.motion (raw hp i j f a (t.embEquiv.symm w)) X) := by
  intro u X
  rw [M.realize_motion,← routed_const M.toFS]
  apply routed_eq
  intro σ
  rw [← M.action]
  exact recode_first hp i j f a T _ σ

include T in
theorem coded_second (w : FinEmb (t.script sp).K t.p) :
    let u := t.site sp M
    let X : M.states := median u y
    routed M.toFS z (coding hp i j f a (t.embEquiv.symm w)) (M.motion (tick hp a) X) =
      routed M.toFS z (global hp a) X := by
  intro u X
  apply routed_eq
  intro σ
  rw [← M.action]
  exact recode_second hp i j f a T _ σ

include T in
theorem event_gap [NeZero N] {P ε : ℝ} (hP : 0 ≤ P) (he : 0 < ε) (hl : 0 < l)
    (hs : (chart hp i j f a z r hc ρ).Wide P)
    (he₁ : let x := Q (t.site sp M) (p.prod y hp) 1
           scaleOf l * (2*√(2*s.beta N l) + 2*r.g.w + 2*dist x (r.g.trim x)) ≤ ε ^ 2)
    (he₂ : scaleOf l * (2 * √(log 2 + ξ * entropy l)) ≤ ε ^ 2)
    (hf : t.Binary i j f) (b : Bool) :
    let X : M.states := median (t.site sp M) y
    (binaryEvent sp hp a b hf).gap (dose M (p.prod y hp) r ρ hc) z P
      (M.realize z X) (routed M.toFS z (global hp a) X) ≤
      (t.script sp).g * (P * z.val.width * (6 * ε) + 6 * M.ordinary z) := by
  intro X
  let Y := M.motion (tick hp a) X
  let C := chart hp i j f a z r hc ρ
  let V := fun w : FinEmb (t.script sp).K t.p => M.motion (move hp i j f a (t.embEquiv.symm w)) X
  have hx : M.Cheap X := cheap_median M y
  have hg : dist ((C.r.g.grade C.x).slice X) ((C.r.g.grade C.x).slice Y) ≤ 2 * ε := by
    unfold Y
    rw [← M.action]
    exact cuts_graded T hp a hl r.g he he₁
  have e (w : FinEmb (t.script sp).K t.p) :
      dist (M.realize z (V w)) (routed M.toFS z (C.a w) X) ≤ z.val.width * (2*ε) := by
    change dist _ (routed M.toFS z (coding hp i j f a (t.embEquiv.symm w)) X) ≤ _
    rw [coded_first T hp i j f a z w,(M.embed_realize z).dist_eq]
    apply mul_le_mul_of_nonneg_left _ z.val.width_pos.le
    unfold V
    rw [dist_comm,← M.action]
    exact cuts_corrected T hp i j f a (t.embEquiv.symm w) hl he he₂
  have h := C.chart_gap hx (hx.motion (tick hp a)) hP hs hg V (routed M.toFS z (global hp a) X)
    e (coded_second T hp i j f a z) (binaryEvent sp hp a b hf).ev
  unfold V at h
  simp_rw [M.realize_motion] at h
  exact h

end
end Tame.Table
