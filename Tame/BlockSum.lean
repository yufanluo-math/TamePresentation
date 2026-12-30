module
public import Tame.BlockEnd

@[expose] public section

/-! Telescoping of the critical prices across both parities. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits
namespace Tame.Aux.Chart
noncomputable section
variable [TapeTheory] [FlagTheory.{1}] {D : Script} {S : FS D} {p : Nat.Primes}
  {R : S.Dose p} {j : S.menu} (C : Chart R j)
  {P d : ℝ} {X Y : S.states} (hx : S.Cheap X) (hy : S.Cheap Y)

def debt (P : ℝ) (X Y : S.states) (k : ℕ) :=
  P * j.val.width * len (X ⊓ C.W k) - C.overlap P X Y (C.W k) -
    (2 * value S j (C.W k) + value S j (C.W (k+1)))

def image (X : S.states) (k : ℕ) := C.W (k+2) ⊔ (X ⊓ C.W k)

include hx hy in
theorem pay_block (hp : 0 ≤ P) (hl : Long R j P d) (hs : C.Wide P)
    (k : ℕ) (hk : k ≤ C.r.g.n) :
    C.debt P X Y k - C.debt P X Y (k+1) ≤
      P * j.val.width * gap (C.image X k) (C.image Y k) := by
  have h := C.inner_bound hx hy hp hl hs k hk
  rw [C.start_piece] at h
  have ht : C.piece X Y k (C.r.index (k+1)) ≤ X ⊓ C.W (k+1) := by
    rw [piece,E,C.r.align]
    exact inf_le_left
  have hd : gap (C.image X k) (C.image Y k) =
      len (X ⊓ C.W k) - len (X ⊓ C.W k ⊓ C.bridge Y k) :=
    (block_gap (X ⊓ C.W k) (Y ⊓ C.W k) (C.W (k+2))).symm
  rw [hd]
  unfold debt
  linarith only [h,mul_le_mul_of_nonneg_left (len_mono ht) (mul_nonneg hp j.val.width_pos.le)]

theorem debt_end (P : ℝ) (X Y : S.states) : C.debt P X Y (C.r.g.n+1) = 0 := by
  have hf : C.W (C.r.g.n+1) = ⊥ := (C.r.g.bands C.x).stop
  have hf' : C.W (C.r.g.n+1+1) = ⊥ := (C.r.g.bands C.x).beyond (Nat.lt_succ_of_le (Nat.le_succ _))
  have h : C.overlap P X Y ⊥ = 0 := by
    have hz (w : FinEmb D.K p) : C.after w P ⊥ = ⊥ := by
      rw [after,Function.comp_apply,(routed_embed S j _).toGrade.bot,FS.Dose.bar,
        WC.Bundle.trace_bot]
    simp only [overlap,common,hz,inf_bot_eq,len_bot,av_const]
  rw [debt,hf,hf',h,value_bot,inf_bot_eq,len_bot]
  ring

theorem debt_start (hp : 0 ≤ P) (X Y : S.states) :
    av D (fun w => gap (C.after w P X) (C.after w P Y)) ≤
      C.debt P X Y 0 + 3 * S.ordinary j := by
  have h (w : FinEmb D.K p) : gap (C.after w P X) (C.after w P Y) =
      P * j.val.width * len X - C.common w P X Y ⊤ := by
    rw [gap,common,(C.after_grade w hp).top,inf_top_eq,(C.after_grade w hp).len_eq]
  simp_rw [h]
  rw [av_sub,av_const,debt,show C.W 0 = ⊤ from (C.r.g.bands C.x).start,inf_top_eq,value_top]
  unfold overlap
  linarith only [value_le S j (C.w_cheap 1)]

include hx hy in
theorem directed (hp : 0 ≤ P) (hl : Long R j P d) (hs : C.Wide P) :
    av D (fun w => gap (C.after w P X) (C.after w P Y)) ≤
      P * j.val.width * (∑ k ∈ Finset.range (C.r.g.n+1), gap (C.image X k) (C.image Y k)) +
      3 * S.ordinary j := by
  have h := accumulate (C.debt P X Y) (fun k => P * j.val.width * gap (C.image X k) (C.image Y k))
    (n := C.r.g.n+1) (fun k hk => C.pay_block hx hy hp hl hs k (Nat.le_of_lt_succ hk))
  rw [C.debt_end,sub_zero,← Finset.mul_sum] at h
  exact (C.debt_start hp X Y).trans (add_le_add_left h _)

end
end Tame.Aux.Chart
