module
public import Tame.Precision

@[expose] public section

/-! Variable-radius versions of OpenAI Math's ShaFiniteness/Terminal/Stage,
Terminal/Renew and Assembly/MeterAux (Apache-2.0). -/
noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.ShaFiniteness.Terminal OAI.NumberTheory.ShaFiniteness.Ops
open Set hiding pair_comm
namespace Tame.Precision
variable [Precision]

def crop {X : Type*} [Flags X] (a x : X) : X :=
  x ⊓ shift a radius ⊔ shift a (-radius)

lemma act_crop {L : Type*} [RankLat L] (m : Meter (F L)) (g : Gate) (a x : F L) :
    m.act g (crop a x) = crop (m.act g a) (m.act g x) := by
  have h := (m.action g).embed
  unfold crop Meter.act gateAct
  rw [h.push_sup, h.push_inf, h.toPush.push_shift, h.toPush.push_shift]

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}
variable (s : Site w B)

theorem dist_crop_le (a : s.X) {x I} (hx : s.meter.Ch I x) (h : size x = 1) :
    dist (cadd a x) (crop a (cadd a x)) ≤ slack := by
  have hcut : -radius ≤ radius := by linarith [radius_pos]
  let y := clip x (-radius) radius
  have test : cadd a y ∈ Icc (shift a (-radius)) (shift a radius) := by
    have hc := inCap_clip x hcut
    rw [← cadd_anchor, ← cadd_anchor]
    exact ⟨cadd_mono le_rfl hc.1, cadd_mono le_rfl hc.2⟩
  apply ((projects_Icc (cadd a x) (monotone_shift a hcut)).dist_le test).trans
  apply (dist_cadd_le ..).trans
  rw [dist_self, zero_add]
  apply (sq_le_sq₀ dist_nonneg slack_pos.le).mp
  apply (gaussian_clip (Assembly.law_unit_chamber s hx h) radius_pos).trans
  rw [NNReal.coe_one,one_pow,mul_one]
  exact err

end Tame.Precision
end
