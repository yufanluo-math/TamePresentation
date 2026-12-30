module
public import Tame.Opposite
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox

@[expose] public section

/-! An antitone chain counts every layer twice when adjacent intervals
are grouped in pairs, including the two exterior intervals. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame
noncomputable section
variable {L : Type 1} [RankLat L]

structure Bands (L : Type 1) [RankLat L] where
  n : ℕ
  W : ℕ → L
  anti : Antitone W
  start : W 0 = ⊤
  stop : W (n+1) = ⊥

namespace Bands
variable (B : Bands L)
theorem beyond {k : ℕ} (h : B.n < k) : B.W k = ⊥ :=
  bot_unique ((B.anti h).trans_eq B.stop)

theorem twice (f : ℕ → ℝ) {n : ℕ} (hn : f (n+1) = 0) (hn' : f (n+2) = 0) :
    ∑ i : Fin (n+2), (f (i.val-1) - f (i.val+1)) = 2 * f 0 := by
  have h (k : ℕ) : f (k-1) - f (k+1) = (f (k-1) + f k) - (f (k+1-1) + f (k+1)) := by
    rw [Nat.add_sub_cancel]
    ring
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun k => (f (k-1) + f k) - (f (k+1-1) + f (k+1))),
    Finset.sum_range_sub' (fun k => f (k-1) + f k)]
  simp only [Nat.zero_sub,show n+2-1 = n+1 by omega,hn,hn']
  ring

def grading : Grading (Fin (B.n+2)) L where
  lo i := B.W (i.val+1)
  hi i := B.W (i.val-1)
  le i := B.anti (by omega)
  mass x := by
    have h := twice (fun i => len (x ⊓ B.W i)) (n := B.n)
      (by simp [B.stop]) (by simp [B.beyond (Nat.lt_add_of_pos_right (by decide : 0 < 2))])
    simpa only [B.start,inf_top_eq] using h

theorem along (x : F L) (h : ∀ k, B.W k = ⊤ ∨ B.W k = ⊥ ∨ ∃ t, B.W k = cut x t) :
    B.grading.Along x := by
  intro t i
  have a (k) : cut x t ≤ B.W k ∨ B.W k ≤ cut x t := by
    rcases h k with ht|hb|⟨r,hr⟩
    · exact Or.inl (le_top.trans_eq ht.symm)
    · exact Or.inr (hb.trans_le bot_le)
    · rw [hr]
      exact (le_total r t).imp (fun e => antitone_cut x e) (fun e => antitone_cut x e)
  exact ⟨a _,a _⟩

end Bands

theorem dist_sq_center {X : Type*} [Flags X] {x : X} {t w : ℝ}
    (h : InCap (t-w) (t+w) x) : dist x (anchor t) ^ 2 ≤ rate X * w ^ 2 := by
  have he : x ≤ shift (anchor (t-w)) (2*w) := by
    rw [anchor,shift_shift,show t-w+2*w = t+w by ring]
    exact h.2
  have hp := dist_sq_le_of_le h.1 he
  rw [dist_sq_eq,size_sq_anchor,pair_anchor_left,len_anchor] at hp
  rw [dist_sq_eq,pair_anchor,size_sq_anchor]
  linear_combination hp

namespace Grading
variable {ι : Type} [Fintype ι] (G : Grading ι L)
theorem component_cap (x : F L) (i : ι) {a b : ℝ} (ha : G.hi i ≤ cut x a)
    (hb : ∀ r, b < r → cut x r ≤ G.lo i) :
    InCap a b (WProd.get (pushF G.slice x) i) := by
  constructor
  · apply anchor_le_iff.mpr
    unfold pushF
    rw [WProd.cut_get,G.grade.toPush.cut_push]
    apply Subtype.ext
    change G.lo i ⊔ (cut x a ⊓ G.hi i) = G.hi i
    rw [inf_eq_right.mpr ha,sup_eq_right.mpr (G.le i)]
  · apply le_anchor_iff.mpr
    intro r hr
    unfold pushF
    rw [WProd.cut_get,G.grade.toPush.cut_push]
    apply Subtype.ext
    change G.lo i ⊔ (cut x r ⊓ G.hi i) = G.lo i
    exact sup_eq_left.mpr (inf_le_left.trans (hb r hr))

theorem product_center (x : F L) (t : ι → ℝ) {w : ℝ} (hw : 0 < w)
    (hr : rate (F L) = 1)
    (hc : ∀ i, InCap (t i - w) (t i + w) (WProd.get (pushF G.slice x) i)) :
    dist (pushF G.slice x) (G.center t) ≤ w := by
  apply (sq_le_sq₀ dist_nonneg hw.le).mp
  rw [WProd.dist_sq_get]
  have hm : ∑ i, (wt i).1 * rate (F (G.Part i)) = 1 := by
    simp only [rate_F]
    rw [← WProd.total_eq,G.grade.total_eq,← rate_F,hr,one_mul]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ?_)).trans_eq
    (show ∑ i, (wt i).1 * (rate (F (G.Part i)) * w^2) = w^2 by
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul,hm,one_mul])
  rw [center,WProd.get_join]
  exact mul_le_mul_of_nonneg_left (dist_sq_center (hc i)) (wt i).2.le

end Grading
end
end Tame
