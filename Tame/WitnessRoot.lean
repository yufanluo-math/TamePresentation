module
public import Tame.BinaryEvent
public import Tame.Removal

@[expose] public section

/-! The arithmetic events give simultaneous control of every switched
pairing from a common family of auxiliary witnesses. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Terminal Real
namespace Tame.Table
open Packet Aux
noncomputable section
variable [TapeTheory] [OpsTheory] {t : Table} {sp : Spectator} {i j : t.I}
  {f : Mask t.H} (hf : t.Binary i j f)
  {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {p : Reg (s.P N l)} {y : Reg (Positions l)} (hp : Disjoint p.bits y.bits)
  {M : Model (t.script sp)} (T : TensorModel (t.site sp M)) (α h : ℝ)
  {d P : ℝ} (hP : 0 < P)

def links (M : Model (t.script sp)) (d : ℝ) (a : Fin N) (b : Bool) :=
  ((binaryEvent sp hp a b hf).probe M.toCabinet d hP).link

include hf hP in
theorem witness_root (q : Nat.Primes) (hl : 0 < l) (hd : 0 < d)
    (hw : Witness (links hf hp hP M d) (Tame.digit M.toFS d q (minusTest (u := t.site sp M) y))
      (Tame.digit M.toFS d q (center T t.g hp α)) (√d/2) (d*(1/200)) (d / 10^100)) :
    RootBounds T hp i j f α h d (1/1000) q := by
  obtain ⟨Z,W,hZ,hW,hn,hs,hc⟩ := hw
  refine ⟨Z,hn,hs,?_⟩
  intro n hN
  let a : Fin N := ⟨n,hN⟩
  let E := fun b => binaryEvent sp hp a b hf
  let A := test (u := t.site sp M) (p := p) i j f h a.val
  let X := Packet.branch (t.site sp M) (p := p) (y := y) i j f a h
  have hm := remove_prefix M E q hd hP (center T t.g hp α) A X
    (fun b v _ => center_fixed T t.g hp i j f a (t.embEquiv.symm v) α)
    (fun b v _ => prior_invariant (u := t.site sp M) hp i j f a (t.embEquiv.symm v) h)
    (fun b v hv => event_image hf sp hp a b M h hv)
    (tail_step (t.site sp M) hp i j f a h hl) hZ (hW a) hn (hc a)
  unfold X at hm
  rw [branch_false] at hm
  simp only [family,dite_eq_left hN]
  exact hm

end
end Tame.Table
