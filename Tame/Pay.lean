module
public import Tame.Routed

@[expose] public section

/-! A uniform estimate on the total cost of each transported cut.
The cancellation of the cash term follows the idea of OpenAI Math,
ShaFiniteness/Activation/FinishCost, Apache-2.0. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits
namespace Tame.Aux
noncomputable section
variable [TapeTheory] [FlagTheory.{1}] [BasicPriceTheory]
  {D : Script} {S : FS D} (j : S.menu) (g : D.Br → Gate)
  {p : Nat.Primes} (R : S.Dose p) {X : S.states} {b e : ℝ}

theorem pay (hx : S.Cheap X) (ha : j.val.t = j.val.a) (hn : j.val.nu ≤ 0.1)
    (h : ∀ σ, R.Fixed (g σ)) (he : 0 ≤ e)
    (hv : ∀ v, |pair (R.Q v) (indic X) + b * len X| ≤ e)
    (hq : |pair R.price (indic X) + b * len X| ≤ e) :
    R.cost j (routed S j g X) ≤ S.ordinary j + 6 * len (routed S j g X) * rootLog D.K + e := by
  let A := routed S j g X
  let m := j.val.width
  let r := j.val.rate
  have hA := routed_mask S j g hx
  have hc := moved_lower (S.slot j) m ha (S.full j) (mask S j hx).good (value_nn S j hx) g
  have hp : (critical S j).price A =
      (R.can j m).price A + S.paid S.view R.hist j A :=
    S.price_paid S.view R.hist j _ hA.good
  have paid : S.paid S.view R.hist j A ≤ r * (m * (e + b * len X)) := by
    refine (R.paid_bound hA).trans (mul_le_mul_of_nonneg_left ?_ j.val.rate_pos.le)
    have one (v) : -pair (pushF (S.realize j) (R.Q v)) (indic A) ≤ m * (e + b * len X) := by
      rw [routed_pair S j g _ (fun σ => h σ v),← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (hv v)).1]) j.val.width_pos.le
    refine (Finset.sum_le_sum (fun v _ =>
      mul_le_mul_of_nonneg_left (one v) (VPlace.weight_pos v).le)).trans_eq ?_
    rw [← Finset.sum_mul,VPlace.sum_weight,one_mul]
  have quo : pair (R.quoteOn j) (indic A) ≤ m * (e - b * len X) := by
    change pair (pushF (S.realize j) R.price) (indic (routed S j g X)) ≤ _
    rw [routed_pair S j g _ (fixed_price g R h)]
    exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (abs_le.mp hq).2) j.val.width_pos.le
  have herr : S.paid S.view R.hist j A + r * pair (R.quoteOn j) (indic A) ≤ e := calc
    _ ≤ _ := add_le_add paid (mul_le_mul_of_nonneg_left quo j.val.rate_pos.le)
    _ = (2 * (j.val.rate * j.val.width)) * e := by dsimp only [m,r]; ring
    _ ≤ e := mul_le_of_le_one_left he (by rw [j.val.rate_mul]; linarith only [hn])
  change -(6 * len A) * rootLog D.K ≤ (critical S j).price A at hc
  rw [hp] at hc
  change S.ordinary j - (R.can j m).price A + r * pair (R.quoteOn j) (indic A) ≤
    S.ordinary j + 6 * len A * rootLog D.K + e
  linarith only [hc,herr]

end
end Tame.Aux
