/- Adapted from OpenAI Math, ShaFiniteness/Thermal/Purity/Collision.lean, Apache-2.0.
   Revision 25d68c071b48. Modified to use the fixed-cardinality parameters
   of Tame.SharpCore. See verification/OPENAI-LICENSE. -/
module
public import Tame.SharpPurityWindow

@[expose] public section

/-!
## Collision

Two distinct tracks have low prediction error measured with the root
valuation, so are close in the isolated window. But for a fresh index,
local distance is a copy of original distance (in L¹).
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FixedPacking

private lemma two {p : Tune} {ι : Type*} [Fintype ι] [Nonempty ι]
    (b x : ι → ℝ) (nn : ∀ i, 0 ≤ b i) (total : ∑ i, b i = 1) (small : ∀ i, b i ≤ 1 - 1/(4*p.P))
    (pos : ∀ i, 0 ≤ x i) {e} (he : 0 < e) (h : ∑ i, b i * x i ≤ e) :
    ∃ i j, i ≠ j ∧ x i ≤ 8*p.P*e ∧ x j ≤ 8*p.P*e := by
  classical
  have get j : ∃ i, i ≠ j ∧ x i ≤ 8*p.P*e := by
    by_contra! ht
    have g : ∀ i, b i * (8*p.P*e) - (if i = j then b j * (8*p.P*e) else 0) ≤ b i * x i := by
      intro i
      split
      · subst i; rw [sub_self]; exact mul_nonneg (nn _) (pos _)
      · rename_i ne
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (ht i ne).le (nn i)
    have k := (Finset.sum_le_sum fun i _ => g i).trans h
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, total, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)] at k
    have hp := p.P_pos
    have eq : (1 - 1/(4*p.P)) * (8*p.P*e) = 8*p.P*e - 2*e := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_right (small j) (show 0 ≤ 8*p.P*e by positivity)]
  obtain ⟨j,_,hj⟩ := get (Classical.ofNonempty)
  obtain ⟨i,ne,hi⟩ := get j
  exact ⟨i,j,ne,hi,hj⟩

namespace Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Tune} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)

lemma signal_fresh {I} (f : r.Early n I) (i j) :
    localErr (r.ν none) (r.signal n i) (r.signal n j) I =
      I.d (r.ν none) * d1 (D.blendFlag i) (D.blendFlag j) := by
  rw [← integral_dist_cut, ← integral_const_mul, localErr]
  simp_rw [dist_eq_d1]
  exact integral_congr_ae (Eventually.of_forall fun z => f.d1 none
    (D.chord_lives i z) (D.chord_lives j z))

include r in
theorem collision [Nonempty ι] :
    ∃ i j, i ≠ j ∧ dist (D.blendFlag i) (D.blendFlag j) ≤ 1 / p.P^4 := by
  obtain ⟨I,k,m,f,small,h⟩ := r.window
  have := p.P_pos
  obtain ⟨i,j,ne,hi,hj⟩ := two _ (r.err k I) (r.draw.post_nn I) (r.draw.post_sum I m)
    small (fun i => localErr_nn ..) (by positivity) h
  have e : d1 (D.blendFlag i) (D.blendFlag j) ≤ 16*p.P * (1 / p.P^13) := by
    apply le_of_mul_le_mul_left _ m
    rw [mass, ← r.signal_fresh k f, ← r.mass I]
    apply (localErr_triangle _ _ (r.predictor k) _ _).trans
    rw [localErr_comm _ (r.signal k i)]
    exact (add_le_add hi hj).trans_eq (by ring)
  refine ⟨i,j,ne,(sq_le_sq₀ dist_nonneg (by positivity)).mp ?_⟩
  apply (dist_sq_cap (D.chord_bound _) (D.chord_bound _)).trans
  rw [sub_neg_eq_add]
  apply (mul_le_mul_of_nonneg_left e (add_nonneg (M_pos p).le (M_pos p).le)).trans
  money

end Frame

open OAI.NumberTheory.HeckeWeil.AR
universe v
theorem Input.collision {p : Tune} {ι : Type} [Fintype ι] [Nonempty ι] [FlagTheory.{v}]
    {L : Type v} [RankLat L] (D : Input p ι L) :
    ∃ i j, i ≠ j ∧ dist (D.blendFlag i) (D.blendFlag j) ≤ 1 / p.P^4 :=
  D.frame.some.collision

end OAI.NumberTheory.ShaFiniteness.FixedPacking
