module
public import Tame.StageEvent
public import OAI.NumberTheory.ShaFiniteness.Cross.Theory

@[expose] public section

/-! Adapted from OpenAI Math, ShaFiniteness/Assembly/CashOut.lean (Apache-2.0).
Cost per individual link with arbitrary observation depth. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Terminal
namespace Tame.Aux
noncomputable section

theorem finance {s g d P : ℝ} (hg : 0 < g) (hd : 0 < d) (hP : 0 < P)
    {ι : Type*} [Fintype ι] {e : Finset ι} (he : 0 < (e.card : ℝ))
    {c₀ c G H z : ℝ} {D A B f : ι → ℝ} (hz : z ≤ s)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (ha' : G / d + (∑ i, A i) / (2*g) ≤ c₀ + z)
    (hb' : H / d + (∑ i, B i) / (2*g) ≤ c + z)
    (hf : ∀ i, f i ≤ d * (D i + A i + B i)) :
    (2 * g * (G+H) + ∑ i ∈ e, f i) / (e.card * P) ≤
      ((2*g*((c₀+s)+(c+s)) + ∑ i ∈ e, D i) / (e.card * P)) * d := by
  have h : (∑ i ∈ e, f i) ≤ d * ((∑ i ∈ e, D i) + (∑ i, A i) + ∑ i, B i) := by
    refine (Finset.sum_le_sum (fun i _ => hf i)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    gcongr <;> aesop
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (mul_pos he hP).le
  field_simp at ha' hb'
  linear_combination h + ha' + hb' + 4 * g * d * hz

theorem afford {s g e P a b G : ℝ} (hs : 0 < s) (hg : 0 < g) (he : 0 < e)
    (hP : 0 < P) (hm : g ≤ 3*e)
    (ha : a+s ≤ P*s/10^102) (hb : b+s ≤ P*s/10^102)
    (hG : G ≤ g * (P*s/10^102)) :
    (2*g*((a+s)+(b+s)) + G) / (e*P) ≤ s/10^100 := by
  rw [div_le_iff₀ (mul_pos he hP)]
  have hz : 0 ≤ e * P * s := by positivity
  linear_combination 2*g*ha + 2*g*hb + hG + (5*P*s/10^102)*hm + (85/10^102)*hz

namespace StageEvent
variable [TapeTheory] {D : Script} {p : Nat.Primes} (E : StageEvent D p)
  {S : FS D} (R : S.Dose p) (j : S.menu) {d P : ℝ} (hP : 0 < P)
  {q : Nat.Primes}

def gap (P : ℝ) (A B : (S.slot j).obj.Cut) : ℝ :=
  ∑ v ∈ E.ev, dist (R.bar j v P (((S.slot j).vert (Op.gate (E.gate v))).map A))
    (R.bar j v P B)

theorem funded (hd : 0 < d) (r : R.Report j q d P)
    {A B} (hA : S.Mask j A) (hB : S.Mask j B) (hfix : ∀ v, R.Fixed (E.gate v))
    {s : ℝ} (hs : 0 < s) (hz : j.val.nu * d ≤ s)
    (ha : R.cost j A + s ≤ P*s/10^102) (hb : R.cost j B + s ≤ P*s/10^102)
    (hG : E.gap R j P A B ≤ D.g * (P*s/10^102)) :
    (E.probe S.toCabinet d hP).link.cost (r.flag A) (r.flag B) ≤ (s/10^100)*d := by
  rw [(E.probe S.toCabinet d hP).cost_eq (r.simple hA) (r.simple hB)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (afford hs D.g_pos E.positive hP E.mass ha hb hG) hd.le)
  exact finance D.g_pos hd hP E.positive hz (r.nonneg hA) (r.nonneg hB)
    (r.budget hA) (r.budget hB) (fun w => r.comparison hA hB (hfix w) w)

end StageEvent
end
end Tame.Aux
