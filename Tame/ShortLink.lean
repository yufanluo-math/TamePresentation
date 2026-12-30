module
public import Tame.StageEvent
public import Tame.Forest

@[expose] public section

/-! Adapted from OpenAI Math, ShaFiniteness/Terminal/Renew.lean
(Apache-2.0). A two-sided estimate for the two readings, with
the same auxiliary flag for both reductions. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Terminal Real

namespace Tame.Aux
noncomputable section
variable [TapeTheory] {D : Script} {p : Nat.Primes}
  (M : Model D) (E : StageEvent D p) (q : Nat.Primes) {d P : ℝ}
  (hd : 0 < d) (hp : 0 < P)

include hd in
theorem trim_between (a x : M.State) :
    digit M.toFS d q (trim a x) ∈ Set.Icc (shift (digit M.toFS d q a) (-cutoff))
      (shift (shift (digit M.toFS d q a) (-cutoff)) width) := by
  have hp' := (M.grade_readout q hd.le).toPush
  rw [shift_shift,show -cutoff + width = cutoff by unfold width;ring,
    digit,pushF,← hp'.push_shift,← hp'.push_shift]
  exact ⟨hp'.push_mono le_sup_right, hp'.push_mono
    (sup_le inf_le_right (monotone_shift _ (by linarith [cutoff_pos])))⟩

include hd in
theorem trim_link (a x y : M.State)
    (ha : ∀ i ∈ E.ev, M.meter.act (E.gate i) a = a)
    (hx : ∀ i ∈ E.ev, M.meter.act (E.gate i) x = y) :
    let R := digit M.toFS d q
    let U := shift (R a) (-cutoff)
    (E.probe M.toCabinet d hp).link.Short U U (R (trim a x)) (R (trim a y)) width := by
  exact ⟨width_pos.le,(E.matched d hp M q hd.le ha).shift _,
    E.matched d hp M q hd.le (fun i hi => by rw [act_trim,ha i hi,hx i hi]),
    trim_between M q hd _ _,trim_between M q hd _ _⟩

include hd in
theorem digit_action (g : Gate) (a b : M.State) :
    pair (digit M.toFS d q (M.meter.act g a)) (digit M.toFS d q (M.meter.act g b)) =
      pair (digit M.toFS d q a) (digit M.toFS d q b) := by
  unfold digit
  rw [Meter.act,M.action,M.push_readout_motion q hd.le,M.push_readout_motion q hd.le,pair_gateAct]

include hd in
theorem residual (B x y : M.State) {Z : F (M.V d).obj.Cut}
    (hn : dist Z (digit M.toFS d q B) ≤ √d / 2)
    (ht : dist x y ≤ tail) :
    let R := digit M.toFS d q
    |cross Z (R B) (R x) (R y)| ≤ d / 2 * tail := by
  have hm := mul_le_mul_of_nonneg_left ht (sqrt_nonneg d)
  apply (abs_cross_le ..).trans
  apply (mul_le_mul hn ((digit_lip M.toFS hd q x y).trans hm) dist_nonneg
    (by positivity)).trans
  exact le_of_eq (by rw [← mul_assoc,div_mul_eq_mul_div,mul_self_sqrt hd.le])

omit [TapeTheory] in
theorem account {d x₀ x₁ h₀ h₁ c₀ c₁ u v e : ℝ}
    (hd : 0 < d) (he : e ≤ d / 10^100)
    (hA : |(c₀-u)-v| ≤ width * e) (hB : |(c₁-u)-v| ≤ width * e)
    (h0 : |x₀ + h₁ - h₀ - c₀| ≤ d / 2 * tail)
    (h1 : |x₁ + h₁ - h₀ - c₁| ≤ d / 2 * tail) :
    |x₁ - x₀| ≤ d * (1/1000) := by
  rw [abs_le] at hA hB h0 h1 ⊢
  have h := mul_le_mul_of_nonneg_left he width_pos.le
  have h' : 2 * (width * (d/10^100)) + d * tail ≤ d * (1/1000) := by
    norm_num [width,cutoff,tail]
    linarith
  constructor <;> linarith only [hA,hB,h0,h1,h,h']

end
end Tame.Aux
