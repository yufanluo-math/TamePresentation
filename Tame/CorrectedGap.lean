module
public import Tame.BranchMatch
public import Tame.DistanceBound

@[expose] public section

/-! Correction at the first endpoint is made after the common chart
has been used for both orientations of the lifting estimate. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits
namespace Tame.Aux.Chart
noncomputable section
variable [TapeTheory] [FlagTheory.{1}] {D : Script} {S : FS D} {p : Nat.Primes}
  {R : S.Dose p} {j : S.menu} (C : Chart R j)
  {P d : ℝ} {X Y : S.states} (hx : S.Cheap X) (hy : S.Cheap Y)

include hx hy in
theorem chart_gap (hp : 0 ≤ P) (hs : C.Wide P) {ε : ℝ}
    (he : dist ((C.r.g.grade C.x).slice X) ((C.r.g.grade C.x).slice Y) ≤ 2 * ε)
    (V : FinEmb D.K p → S.states) (B : (S.slot j).obj.Cut)
    (ha : ∀ w, dist (S.realize j (V w)) (routed S j (C.a w) X) ≤ j.val.width * (2*ε))
    (hb : ∀ w, routed S j (C.a w) Y = B) (I : Finset (FinEmb D.K p)) :
    ∑ w ∈ I, dist (R.bar j w P (S.realize j (V w))) (R.bar j w P B) ≤
      D.g * (P * j.val.width * (6*ε) + 6 * S.ordinary j) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
    (fun _ _ _ => dist_nonneg)).trans ?_
  have e (w) :
      dist (R.bar j w P (S.realize j (V w))) (R.bar j w P B) ≤
        P * (j.val.width * (2 * ε)) + dist (C.after w P X) (C.after w P Y) := by
    refine (dist_triangle _ (C.after w P X) _).trans (add_le_add ?_ ?_)
    · exact (((R.can j j.val.width).grade_trace (v w) hp).toPush.dist_le _ _).trans
        (mul_le_mul_of_nonneg_left (ha w) hp)
    · rw [after,Function.comp_apply,Function.comp_apply,hb]
  refine (Finset.sum_le_sum fun w _ => e w).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add (sum_le_of_av_le D (av_const D p _).le) (C.charged_dist hx hy hp hs)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he
    (mul_nonneg D.g_pos.le (mul_nonneg hp j.val.width_pos.le))]

end
end Tame.Aux.Chart
