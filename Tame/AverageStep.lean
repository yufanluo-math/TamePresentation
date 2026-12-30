module
public import Tame.BlockAlgebra
public import Tame.EmbeddingAverage
public import Tame.LocalStep

@[expose] public section

/-! The potential for the inner summation includes the unused part of
the long-window reduction. Its difference accounts for all losses
at a fine step. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits
namespace Tame.Aux.Chart
noncomputable section
variable [TapeTheory] [FlagTheory.{1}] {D : Script} {S : FS D} {p : Nat.Primes}
  {R : S.Dose p} {j : S.menu} (C : Chart R j) (w : FinEmb D.K p)
  {P d : ℝ} {X Y : S.states} (hx : S.Cheap X) (hy : S.Cheap Y)

def common (P : ℝ) (X Y Z : S.states) :=
  len (C.after w P X ⊓ C.after w P Y ⊓ C.after w P Z)

def slip (d : ℝ) (X Y : S.states) (k i : ℕ) :=
  gap (C.oldMap w d (C.piece X Y k i)) (C.joined w d Y k)

def overlap (P : ℝ) (X Y Z : S.states) := av D (fun w => C.common w P X Y Z)

def residue (d : ℝ) (X Y : S.states) (k i : ℕ) := av D (fun w => C.slip w d X Y k i)

def fine (P d : ℝ) (X Y : S.states) (k i : ℕ) :=
  P * j.val.width * len (C.piece X Y k i) - C.overlap P X Y (C.E i) -
    C.residue d X Y k i - value S j (C.E i) + value S j (C.piece X Y k i)

include hx hy in
theorem pointwise (hp : 0 ≤ P) (hl : Long R j P d) (hs : C.Wide P)
    (k i : ℕ) (hi : i < C.r.index (k+1)) :
    P * j.val.width * (len (C.piece X Y k i) - len (C.piece X Y k (i+1))) ≤
      (C.common w P X Y (C.E i) - C.common w P X Y (C.E (i+1))) +
      (C.slip w d X Y k i - C.slip w d X Y k (i+1)) +
      Terminal.loss (C.oldMap w P) (C.piece X Y k i) (C.E (i+1)) := by
  have h := C.step w hx hy hp hl hs k i hi
  have he := gap_add_loss (old_grade S j w (C.a w) hp) (C.piece X Y k i) (C.E (i+1))
  rw [C.next] at he
  rw [← he]
  have hn : C.after w P (C.E (i+1)) ≤ C.after w P (C.E i) :=
    (C.after_grade w hp).mono (C.r.mesh.W_anti _ (Nat.le_succ _))
  rw [nested_gap _ hn] at h
  exact add_le_add_left h _

include hx hy in
theorem fine_mono (hp : 0 ≤ P) (hl : Long R j P d) (hs : C.Wide P)
    (k i : ℕ) (hi : i < C.r.index (k+1)) :
    C.fine P d X Y k i ≤ C.fine P d X Y k (i+1) := by
  have h := le_av D (fun w => C.pointwise w hx hy hp hl hs k i hi)
  rw [av_add,av_add,av_sub,av_sub] at h
  have hb := average_loss S j R.active hp C.a (C.cheap_piece hx hy k i) (C.e_cheap (i+1))
  rw [C.next] at hb
  have hu : C.piece X Y k i ⊔ C.E (i+1) ≤ C.E i :=
    sup_le (inf_le_left.trans inf_le_right) (C.r.mesh.W_anti _ (Nat.le_succ _))
  have hc := price_mono S j ((C.cheap_piece hx hy k i).sup (C.e_cheap _)) (C.e_cheap _) hu
  unfold fine overlap residue
  unfold oldMap at h
  unfold av at h ⊢
  linarith only [h,hb,hc]

end
end Tame.Aux.Chart
