module
public import Tame.DeepBlock

@[expose] public section

/-! Application of the two maps to an actual charged plate. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits
namespace Tame.Aux.Chart
noncomputable section
variable [TapeTheory] [FlagTheory.{1}] {D : Script} {S : FS D} {p : Nat.Primes}
  {R : S.Dose p} {j : S.menu} (C : Chart R j) (w : FinEmb D.K p)
  {P d : ℝ} {X Y : S.states} (hx : S.Cheap X) (hy : S.Cheap Y)

def bridge (Y : S.states) (k : ℕ) := (Y ⊓ C.W k) ⊔ C.W (k+2)
def piece (X Y : S.states) (k i : ℕ) := X ⊓ C.E i ⊓ C.bridge Y k
def joined (d : ℝ) (Y : S.states) (k : ℕ) :=
  C.oldMap w d (Y ⊓ C.W k) ⊔ C.oldMap w d (C.W (k+2))

theorem cheap_piece (hx : S.Cheap X) (hy : S.Cheap Y) (k i : ℕ) :
    S.Cheap (C.piece X Y k i) :=
  (hx.inf (C.e_cheap _)).inf ((hy.inf (C.w_cheap _)).sup (C.w_cheap _))

theorem next (X Y : S.states) (k i : ℕ) :
    C.piece X Y k i ⊓ C.E (i+1) = C.piece X Y k (i+1) := by
  have h : C.E (i+1) ≤ C.E i := C.r.mesh.W_anti _ (Nat.le_succ _)
  rw [piece,piece,inf_right_comm _ (C.bridge Y k),inf_assoc X,inf_eq_right.mpr h]

theorem after_grade (hp : 0 ≤ P) : Grade (P * j.val.width) (C.after w P) :=
  ((R.can j j.val.width).grade_trace (v w) hp).comp (routed_embed S j _).toGrade

include hx hy in
theorem step (hp : 0 ≤ P) (hl : Long R j P d) (hs : C.Wide P)
    (k i : ℕ) (hi : i < C.r.index (k+1)) :
    gap (C.oldMap w P (C.piece X Y k i)) (C.oldMap w P (C.E (i+1))) ≤
      gap (C.after w P X ⊓ C.after w P Y ⊓ C.after w P (C.E i))
        (C.after w P (C.E (i+1))) +
      (gap (C.oldMap w d (C.piece X Y k i)) (C.joined w d Y k) -
       gap (C.oldMap w d (C.piece X Y k (i+1))) (C.joined w d Y k)) := by
  let n : Fin ((C.r.grid C.pos).n+1) := ⟨i,hi.trans_le (C.r.bound _)⟩
  have hr := C.red_mono w
  have hw := C.weight w n i le_rfl (Nat.le_succ i)
  have hw' := (C.weight w n (i+1) (Nat.le_succ _) le_rfl).down P
  rw [← (S.slot j).shift_down] at hw'
  have ht : C.piece X Y k (i+1) ≤ C.piece X Y k i ⊓ C.E (i+1) := (C.next X Y k i).ge
  exact window_bound ((S.slot j).pow_pos (v w) (C.time_nn n)) (C.into_long w hl n)
    (C.shrink w) ((L w j).down_anti hl.1) ((L w j).down_le hp) ((K w R j).down_le hp)
    (hr (show C.piece X Y k i ≤ X from inf_le_left.trans inf_le_left))
    (hr (inf_le_left.trans inf_le_right))
    (hr (show Y ⊓ C.W k ≤ Y from inf_le_left))
    (hr (ht.trans inf_le_left)) (hr (ht.trans inf_le_right))
    (C.stable w hx) (C.stable w hy) (C.stable w (C.e_cheap i)) (C.stable w (C.e_cheap (i+1)))
    hw hw' (fun _ hz ht => C.deep w hs k n hi hz ht)

end
end Tame.Aux.Chart
