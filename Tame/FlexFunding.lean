module
public import Tame.Precision

@[expose] public section

/-! Adapted from OpenAI Math, ShaFiniteness/Assembly/CashOut.lean (Apache-2.0).
Cost per individual link with arbitrary observation depthFlex. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Terminal
namespace Tame.Aux
noncomputable section
open Tame.Precision
variable [Precision]

theorem affordFlex {s g e P a b G : ℝ} (hs : 0 < s) (hg : 0 < g) (he : 0 < e)
    (hP : 0 < P) (hm : g ≤ 3*e)
    (ha : a+s ≤ P*s/(100*bank)) (hb : b+s ≤ P*s/(100*bank))
    (hG : G ≤ g * (P*s/(100*bank))) :
    (2*g*((a+s)+(b+s)) + G) / (e*P) ≤ s/bank := by
  rw [div_le_iff₀ (mul_pos he hP)]
  have hz : 0 ≤ e * P * s := by positivity
  have hbank := bank_pos
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) 2*g*ha + 2*g*hb + hG + (5*P*s/(100*bank))*hm + (85/(100*bank))*hz

namespace StageEvent
variable [TapeTheory] {D : Script} {p : Nat.Primes} (E : StageEvent D p)
  {S : FS D} (R : S.Dose p) (j : S.menu) {d P : ℝ} (hP : 0 < P)
  {q : Nat.Primes}

theorem fundedFlex (hd : 0 < d) (r : R.Report j q d P)
    {A B} (hA : S.Mask j A) (hB : S.Mask j B) (hfix : ∀ v, R.Fixed (E.gate v))
    {s : ℝ} (hs : 0 < s) (hz : j.val.nu * d ≤ s)
    (ha : R.cost j A + s ≤ P*s/(100*bank)) (hb : R.cost j B + s ≤ P*s/(100*bank))
    (hG : E.gap R j P A B ≤ D.g * (P*s/(100*bank))) :
    (E.probe S.toCabinet d hP).link.cost (r.flag A) (r.flag B) ≤ (s/bank)*d := by
  rw [(E.probe S.toCabinet d hP).cost_eq (r.simple hA) (r.simple hB)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (affordFlex hs D.g_pos E.positive hP E.mass ha hb hG) hd.le)
  exact finance D.g_pos hd hP E.positive hz (r.nonneg hA) (r.nonneg hB)
    (r.budget hA) (r.budget hB) (fun w => r.comparison hA hB (hfix w) w)

end StageEvent
end
end Tame.Aux
