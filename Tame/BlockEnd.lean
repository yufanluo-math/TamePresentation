module
public import Tame.AverageStep

@[expose] public section

/-! Each coarse block is charged a single long-window defect. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits
namespace Tame.Aux.Chart
noncomputable section
variable [TapeTheory] [FlagTheory.{1}] {D : Script} {S : FS D} {p : Nat.Primes}
  {R : S.Dose p} {j : S.menu} (C : Chart R j)
  {P d : ℝ} {X Y : S.states} (hx : S.Cheap X) (hy : S.Cheap Y)

theorem residue_nn (d : ℝ) (X Y : S.states) (k i : ℕ) : 0 ≤ C.residue d X Y k i :=
  le_av D fun _ => gap_nonneg ..

include hy in
theorem residue_bound (hd : 0 ≤ d) (X : S.states) (k i : ℕ) :
    C.residue d X Y k i ≤ value S j (C.W k) - value S j (C.W (k+2)) := by
  let A := Y ⊓ C.W k
  let B := C.W (k+2)
  have ha : S.Cheap A := hy.inf (C.w_cheap _)
  have hb : S.Cheap B := C.w_cheap _
  have hu : A ⊔ B ≤ C.W k := sup_le inf_le_right (C.r.g.W_anti _ (by omega))
  have h₁ := price_mono S j (ha.inf hb) ha inf_le_left
  have h₂ := price_mono S j (ha.sup hb) (C.w_cheap _) hu
  have hl : C.residue d X Y k i ≤
      av D (fun w => Terminal.loss (C.oldMap w d) A B) := by
    apply av_mono
    intro w
    refine (gap_mono_left ((old_grade S j w (C.a w) hd).mono
      (show C.piece X Y k i ≤ A ⊔ B from inf_le_right)) _).trans_eq ?_
    exact long_gap (old_grade S j w (C.a w) hd) A B
  refine hl.trans ((average_loss S j R.active hd C.a ha hb).trans ?_)
  change _ ≤ value S j (C.W k) - value S j B
  linarith only [h₁,h₂]

theorem start_piece (X Y : S.states) (k : ℕ) :
    C.piece X Y k (C.r.index k) = X ⊓ C.W k ⊓ C.bridge Y k := by
  rw [piece,E,C.r.align]

include hx hy in
theorem inner_bound (hp : 0 ≤ P) (hl : Long R j P d) (hs : C.Wide P)
    (k : ℕ) (hk : k ≤ C.r.g.n) :
    P * j.val.width * (len (C.piece X Y k (C.r.index k)) -
        len (C.piece X Y k (C.r.index (k+1)))) ≤
      C.overlap P X Y (C.W k) - C.overlap P X Y (C.W (k+1)) +
      (value S j (C.W k) - value S j (C.W (k+1))) +
      (value S j (C.W k) - value S j (C.W (k+2))) := by
  have h := decreases (C.fine P d X Y k) (C.r.step k hk).le
    (fun i _ hi => C.fine_mono hx hy hp hl hs k i hi)
  have ha (l : ℕ) : C.E (C.r.index l) = C.W l := C.r.align _ _
  unfold fine at h
  rw [ha,ha] at h
  have ht : C.piece X Y k (C.r.index (k+1)) ≤ C.piece X Y k (C.r.index k) :=
    inf_le_inf (inf_le_inf le_rfl (C.r.mesh.W_anti _ (C.r.step k hk).le)) le_rfl
  have hm := price_mono S j (C.cheap_piece hx hy _ _) (C.cheap_piece hx hy _ _) ht
  linarith only [h,hm,C.residue_bound hy (hp.trans hl.1) X k (C.r.index k),
    C.residue_nn d X Y k (C.r.index (k+1))]

end
end Tame.Aux.Chart
