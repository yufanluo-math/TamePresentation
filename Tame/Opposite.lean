module
public import Tame.IntervalGrade

@[expose] public section

/-! Exact opposition survives grading. Opponents are equidistant from
the opposite constant on each component of a product. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR MeasureTheory
namespace Tame
noncomputable section
variable {L : Type 1} [RankLat L] {ι : Type} [Fintype ι]

theorem dist_opposite {x y : F L} (h : cadd x y = 0) (t : ℝ) :
    dist y (anchor (-t)) = dist x (anchor t) := by
  have he : size x = size y := by
    have e := dist_cadd_left x y
    rwa [h,dist_origin_left] at e
  have hl : len x + len y = 0 := by rw [← len_cadd,h,len_zero]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq_eq,dist_sq_eq,he,size_sq_anchor,size_sq_anchor,pair_anchor,pair_anchor]
  linear_combination 2*t*hl

namespace Grading
variable (G : Grading ι L)

def Along (x : F L) := ∀ t, G.Among (cut x t)

theorem compatible {x : F L} (h : G.Along x) (y : F L) :
    gap (pushF G.slice x) (pushF G.slice y) = 1 * gap x y := by
  unfold pushF
  rw [← integral_gap_cut,← integral_gap_cut x,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [G.grade.toPush.cut_push,G.grade.toPush.cut_push,gap_eq,← G.meet (h _),G.grade.len_eq,
    G.grade.len_eq,gap_eq,mul_sub]

theorem along_dist {x : F L} (h : G.Along x) (y : F L) :
    dist (pushF G.slice y) (pushF G.slice x) ^ 2 = 1 * dist y x ^ 2 := by
  apply dist_sq_of_displ zero_le_one
  apply displ_scale_of_call zero_le_one
  intro t
  unfold pushF
  rw [call,← G.grade.toPush.push_shift]
  exact G.compatible h _

theorem opposite {x y : F L} (h : G.Along x) (ho : cadd x y = 0) :
    cadd (pushF G.slice x) (pushF G.slice y) = 0 := by
  have he := G.along_dist h y
  unfold pushF at he ⊢
  rw [cadd_comm,← G.grade.toPush.push_cadd he,cadd_comm,ho,G.grade.toPush.push_zero]

def center (t : ι → ℝ) : F G.Parts := WProd.join (fun i => anchor (t i))

theorem opposite_dist {x y : F G.Parts} (h : cadd x y = 0) (t : ι → ℝ) :
    dist y (G.center (-t)) = dist x (G.center t) := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [WProd.dist_sq_get,WProd.dist_sq_get]
  apply Finset.sum_congr rfl
  intro i _
  have hi := congrArg (fun z => WProd.get z i) h
  simp only [WProd.get_cadd,WProd.get_zero] at hi
  rw [center,center,WProd.get_join,WProd.get_join,Pi.neg_apply,dist_opposite hi]

theorem opponents {x y z : F L} (h : G.Along x) (hy : cadd x y = 0) (hz : cadd x z = 0)
    (t : ι → ℝ) : dist (pushF G.slice y) (pushF G.slice z) ≤
      2 * dist (pushF G.slice x) (G.center t) := by
  refine (dist_triangle _ (G.center (-t)) _).trans ?_
  rw [dist_comm (G.center _),G.opposite_dist (G.opposite h hy),G.opposite_dist (G.opposite h hz),
    two_mul]

end Grading
end
end Tame
