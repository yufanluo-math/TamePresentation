module
public import Tame.Bands
public import Tame.GradeDefect

@[expose] public section

/-! Coarse uniform grid with two tails. The center in each component
is the middle grid value. No bound on the size of the ambient alphabet
occurs in the local error. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame
noncomputable section
variable {L : Type 1} [RankLat L]

structure Mesh where
  n : ℕ
  a : ℝ
  w : ℝ
  pos : 0 < w

namespace Mesh
variable (g : Mesh) (x : F L)

def atLevel (i : ℕ) := g.a + i * g.w
def top := g.atLevel g.n
def trim := clip x g.a g.top

theorem first : g.atLevel 0 = g.a := by simp [atLevel]
theorem strict : StrictMono g.atLevel := by
  intro i j h
  exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast h) g.pos) _

theorem add (i : ℕ) : g.atLevel (i+1) = g.atLevel i + g.w := by
  simp [atLevel]
  ring

theorem cap : InCap g.a g.top (g.trim x) :=
  inCap_clip x (g.first.symm.trans_le (g.strict.monotone (Nat.zero_le g.n)))

def W (k : ℕ) : L :=
  if k = 0 then ⊤ else if k ≤ g.n then cut x (g.atLevel k) else ⊥

theorem W_anti : Antitone (g.W x) := by
  intro i j h
  unfold W
  split_ifs with h₁ h₂ h₃ h₄ <;>
    first | exact le_top | exact bot_le | exact antitone_cut x (g.strict.monotone h) | omega

def bands : Bands L where
  n := g.n
  W := g.W x
  anti := g.W_anti x
  start := by simp [W]
  stop := by simp [W]

abbrev grade := (g.bands x).grading

theorem along : (g.grade x).Along x := by
  apply (g.bands x).along
  intro k
  simp only [bands,W]
  split_ifs <;> simp

theorem start {k : ℕ} (hk : k ≤ g.n) :
    g.W x k = cut (g.trim x) (g.atLevel k) := by
  rw [trim,cut_clip,ite_eq_left (show g.atLevel k ≤ g.top from g.strict.monotone hk)]
  rw [W,ite_eq_left hk,← g.first]
  simp only [g.strict.le_iff_le,Nat.le_zero]

theorem center_cap (i : Fin (g.n+2)) :
    InCap (g.atLevel i.val - g.w) (g.atLevel i.val + g.w)
      (WProd.get (pushF (g.grade x).slice (g.trim x)) i) := by
  apply (g.grade x).component_cap
  · change g.W x (i.val-1) ≤ _
    rw [g.start x (by omega)]
    apply antitone_cut
    have h := g.strict.monotone (show i.val ≤ i.val-1+1 by omega)
    rw [g.add] at h
    linarith
  · intro t ht
    change _ ≤ g.W x (i.val+1)
    rw [← g.add] at ht
    by_cases h : i.val+1 ≤ g.n
    · rw [g.start x h]
      exact antitone_cut _ ht.le
    · rw [le_anchor_iff.mp (g.cap x).2 t
        ((g.strict.monotone (le_of_not_ge h)).trans_lt ht)]
      exact bot_le

theorem center_bound (hr : rate (F L) = 1) :
    dist (pushF (g.grade x).slice x) ((g.grade x).center (fun i => g.atLevel i.val)) ≤
      dist x (g.trim x) + g.w := by
  have h := (g.grade x).grade.toPush.dist_push_sq_le (Y := F (g.grade x).Parts) x (g.trim x)
  rw [one_mul] at h
  exact (dist_triangle _ _ _).trans (add_le_add ((sq_le_sq₀ dist_nonneg dist_nonneg).mp h)
    ((g.grade x).product_center _ _ g.pos hr (g.center_cap x)))

theorem compare (hr : rate (F L) = 1) (v a b : F L) {β : ℝ}
    (ha : cadd x a = 0) (hb : cadd x b = 0)
    (he : -β ≤ pair v x + pair v a) (he' : -β ≤ pair v x + pair v b) :
    dist (pushF (g.grade x).slice (cadd v a)) (pushF (g.grade x).slice (cadd v b)) ≤
      2 * √(2*β) + 2*g.w + 2*dist x (g.trim x) := by
  let G := g.grade x
  have h := g.along x
  have hd := G.opponents h ha hb (fun i => g.atLevel i.val)
  exact (grade_compare G.grade v a b x (G.opposite h ha) (G.opposite h hb) he he'
    (hd.trans (mul_le_mul_of_nonneg_left (g.center_bound x hr) (by norm_num)))).trans_eq (by ring)

end Mesh
end
end Tame
