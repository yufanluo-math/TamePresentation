module
public import Tame.Opening
public import OAI.NumberTheory.ShaFiniteness.Cross.Readout

@[expose] public section

/-! Every test has cuts in the original cheap sublattice, including
the complementary letter and both switched readings. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
namespace Tame.Table
open Packet Tame.Polar Tame.Comparison
noncomputable section
variable [TapeTheory] [OpsTheory] {t : Table} {sp : Spectator}
  {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  (M : Model (t.script sp)) (T : TensorModel (t.site sp M))
  {p : Reg (s.P N l)} {y : Reg (Positions l)}
  (hpy : Disjoint p.bits y.bits) (i j : t.I) (f : Mask t.H) (α h : ℝ)

omit [OpsTheory] in
theorem read_lives {A : Type*} (r : TapeBits → A) :
    Lives M.cheapLattice (M.meter.read r) := M.cheap_read r

omit [OpsTheory] in
theorem path_lives (n : ℕ) :
    Lives M.cheapLattice (Apath M.meter p i j f h n) := by
  unfold Apath Prefix.path
  exact ((read_lives M _).dil h).cadd (read_lives M _)

theorem test_lives (n : ℕ) :
    Lives M.cheapLattice (test (u := t.site sp M) (p := p) i j f h n) :=
  (path_lives M (p := p) i j f h n).dil _

theorem branch_lives (a : Fin N) (b : Bit) :
    Lives M.cheapLattice (branchTest (u := t.site sp M) (p := p) (y := y) i j f h a b) :=
  ((path_lives M (p := p) i j f h a.val).cadd
    (read_lives M (fun w => symbols i (p w) a + b • y w))).dil _

theorem minus_lives (y : Reg (Positions l)) :
    Lives M.cheapLattice (minusTest (u := t.site sp M) y) := by
  have hl : Lives M.cheapLattice (neg M.meter y.bits) := M.cheap_dial _
  exact hl.dil _

theorem family_lives :
    let z := family T t.g hpy i j f α h
    ∀ x ∈ tests z.T z.D z.S N, Lives M.cheapLattice x := by
  intro z x hx
  rcases hx with rfl|⟨n,_,rfl⟩|⟨n,hn,rfl⟩
  · exact minus_lives M y
  · exact test_lives M (p := p) i j f h n
  · simp only [z,family,dite_eq_left hn]
    exact branch_lives M (p := p) (y := y) i j f h ⟨n,hn⟩ 1

end
end Tame.Table
