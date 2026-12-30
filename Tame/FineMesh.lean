module
public import Tame.Coarse
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsPush

@[expose] public section

/-! Arithmetic refinements of the same coarse grid. The lower endpoint
is shifted and the upper endpoint is exactly zero. The estimate of the
rounding error follows the argument of OpenAI Math, ShaFiniteness/Chi/Score.lean
(Apache-2.0), with arbitrary cutoffs and scale. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame
noncomputable section

structure Refinement where
  g : Mesh
  k : ℕ
  kpos : 0 < k

namespace Refinement
variable (r : Refinement) {L : Type 1} [RankLat L]
def mesh : Mesh where
  n := r.g.n * r.k
  a := r.g.a
  w := r.g.w / r.k
  pos := div_pos r.g.pos (by exact_mod_cast r.kpos)

theorem level (i : ℕ) : r.mesh.atLevel (i*r.k) = r.g.atLevel i := by
  have hk : (r.k : ℝ) ≠ 0 := by exact_mod_cast r.kpos.ne'
  simp only [Mesh.atLevel,mesh,Nat.cast_mul]
  field_simp

theorem top : r.mesh.top = r.g.top := r.level _

def index (j : ℕ) := if j ≤ r.g.n then j*r.k else r.mesh.n+1

theorem step (j : ℕ) (hj : j ≤ r.g.n) : r.index j < r.index (j+1) := by
  rw [index,index,ite_eq_left hj]
  split
  · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) r.kpos
  · exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hj)

theorem align (j : ℕ) (x : F L) : r.mesh.W x (r.index j) = r.g.W x j := by
  have hk := r.kpos
  unfold index Mesh.W
  split
  next h =>
    rw [r.level,ite_eq_left (show j*r.k ≤ r.mesh.n from Nat.mul_le_mul_right _ h)]
    simp [hk.ne']
  next h => simp [Nat.ne_zero_of_lt (Nat.lt_of_not_ge h)]

theorem zero : r.index 0 = 0 := by simp [index]
theorem last : r.index (r.g.n+1) = r.mesh.n+1 := by simp [index]

variable {t : ℝ} (ht : 0 < t)
def cash (t : ℝ) := t * r.g.top
def grid (ht : 0 < t) := Levels.uniform r.mesh.n (t * r.g.a + (-r.cash t))
  (t * r.mesh.w) (mul_pos ht r.mesh.pos)

theorem grid_at (i : Fin (r.grid ht).n.succ) :
    r.grid ht i = t * r.mesh.atLevel i.val - r.cash t := by
  change t * r.g.a + -r.cash t + i.val * (t*r.mesh.w) = t * (r.g.a + i.val*r.mesh.w) - r.cash t
  ring

theorem grid_hi : (r.grid ht).hi = 0 := by
  rw [Levels.hi,r.grid_at]
  change t * r.mesh.top - r.cash t = 0
  rw [r.top,cash,sub_self]

theorem mesh_le : (r.grid ht).mesh ≤ t * r.mesh.w :=
  Levels.mesh_le _ (mul_pos ht r.mesh.pos).le (fun _ => (Levels.uniform_jump ..).le)

def charge (x : F L) := (r.grid ht).round (shift (dil t x) (-r.cash t))

theorem cut_charge (x : F L) (i : Fin (r.grid ht).n) :
    cut (r.charge ht x) (r.grid ht i.succ) = r.mesh.W x (i.val+1) := by
  rw [charge,Levels.cut_round,cut_shift,cut_dil ht,r.grid_at,sub_neg_eq_add,
    sub_add_cancel,mul_div_cancel_left₀ _ ht.ne']
  rw [Mesh.W,ite_eq_right (Nat.succ_ne_zero _),ite_eq_left
    (show i.val+1 ≤ r.mesh.n from i.isLt)]
  rfl

theorem near (x : F L) (hr : rate (F L) = 1) :
    dist (shift (r.charge ht x) (r.cash t)) (dil t x) ≤
      t * r.mesh.w + t * dist x (r.g.trim x) := by
  rw [dist_shift_left,charge]
  refine (dist_triangle _ _ _).trans ((add_le_add_left ((r.grid ht).dist_round_clip _) _).trans ?_)
  rw [r.grid_hi,hr,sqrt_one,one_mul,grid,Levels.uniform_lo,
    show 0 = t * r.g.top + (-r.cash t) by rw [cash,add_neg_cancel],
    ← shift_clip,← dil_clip ht.le,dist_shift,dist_dil ht.le,dist_comm]
  exact add_le_add (r.mesh_le ht) le_rfl

end Refinement
end
end Tame
