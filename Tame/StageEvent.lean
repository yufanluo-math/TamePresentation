module
public import Tame.ArithmeticReadout
public import OAI.NumberTheory.ShaFiniteness.Assembly.Event

@[expose] public section

/-! Adapted from OpenAI Math, ShaFiniteness/Assembly/Event.lean (Apache-2.0).
Here the batch uses an arbitrary positive observation depth and has
density at least one third, independently of the size of any auxiliary set. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Terminal

namespace Tame.Aux
noncomputable section
structure StageEvent (D : Script) (p : Nat.Primes) where
  ev : Finset (FinEmb D.K p)
  gate : FinEmb D.K p → Gate
  mass : D.g ≤ 3 * ev.card

namespace StageEvent
variable {D : Script} {p : Nat.Primes} (E : StageEvent D p)
  (S : Cabinet D) (d : ℝ) {P : ℝ} (hp : 0 < P)

theorem positive : 0 < (E.ev.card : ℝ) :=
  pos_of_mul_pos_right (D.g_pos.trans_le E.mass) (by norm_num)

theorem nonempty : E.ev.Nonempty := Finset.card_pos.mp (by exact_mod_cast E.positive)

theorem rebate {x y} (hx : (S.V d).Good x) (hy : (S.V d).Good y) :
    let H := fun z => -(S.V d).price z
    ∑ i ∈ E.ev, loss ((S.V d).trace ⟨p,i⟩ P) x y ≤
      D.g * ((H x + H y) - (H (x ⊓ y) + H (x ⊔ y))) := by
  let emb : FinEmb D.K p ↪ FinPlace D.K := ⟨fun i => ⟨p,i⟩, by intro; simp⟩
  have he := WC.Bundle.loss_rebate hx hy (E.ev.map emb) P
  simp only [Finset.sum_map, Script.wt, ← Finset.mul_sum] at he
  dsimp only
  rw [← inv_mul_le_iff₀ D.g_pos]
  linarith! only [he]

def probe : Probe.{1,1} {z | (S.V d).Good z} E.ev where
  lattice := (S.V d).lattice_good
  bot_mem := (S.V d).good_bot
  top_mem := (S.V d).good_top
  ne := E.nonempty
  g := D.g
  hn := D.g_pos.le
  ht x := -(S.V d).price x
  nn {x} hx := by
    have h := (S.neutral d).le x
    rw [WC.Bundle.Good.price hx] at h
    exact neg_nonneg.mpr (WithBot.coe_le_coe.mp h)
  ht_bot := by rw [(S.V d).price_bot,neg_zero]
  ht_top := by rw [(S.V d).price_top,(S.neutral d).mass,neg_zero]
  M i := ((S.V d).bar ⟨p,i⟩ P).Cut
  q i := (S.V d).trace ⟨p,i⟩ P ∘ S.sendMotion d (E.gate i)
  r i := (S.V d).trace ⟨p,i⟩ P
  p := P
  pos := hp
  gradeR _ := (S.V d).grade_trace _ hp.le
  gradeQ i := by
    simpa only [mul_one] using ((S.V d).grade_trace ⟨p,i⟩ hp.le).comp
      (S.sendMotion d (E.gate i)).embed.toGrade
  inv i _ _ _ _ := by
    refine (S.send_gate_integral d (E.gate i)).dist_trace_map
      (S.send_gate_integral d (E.gate i)⁻¹) (fun x => ?_) _ hp.le _ _
    change (S.send (Op.gate ((E.gate i)⁻¹)) d d * S.send (Op.gate (E.gate i)) d d) x = _
    rw [← S.send_gate_mul,inv_mul_cancel,S.send_gate_one]
    rfl
  rebate := E.rebate S d

theorem matched [TapeTheory] (M : Model D) (q : Nat.Primes) (hd : 0 ≤ d)
    {x y : M.State} (h : ∀ i ∈ E.ev, M.meter.act (E.gate i) x = y) :
    (E.probe M.toCabinet d hp).link.Match (digit M.toFS d q x) (digit M.toFS d q y) := by
  intro t
  unfold digit
  rw [M.cut_push_readout q hd,M.cut_push_readout q hd]
  have hx := M.neutral_readout q d (cut x t)
  have hy := M.neutral_readout q d (cut y t)
  refine (E.probe M.toCabinet d hp).free hx.good hy.good
    (neg_eq_zero.mpr hx.price) (neg_eq_zero.mpr hy.price) ?_
  intro i hi
  apply congrArg ((M.V d).trace _ _)
  change M.sendMotion d (E.gate i) (M.readout q d (cut x t)) = _
  rw [← M.readout_motion,← M.action,← cut_gateAct]
  exact congrArg (fun a => M.readout q d (cut a t)) (h i hi)

end StageEvent
end
end Tame.Aux
