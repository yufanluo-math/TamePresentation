module
public import Tame.Moving
public import OAI.NumberTheory.ShaFiniteness.Assembly.MeterAux

@[expose] public section

/-! Gaussian tail control independent of the prefix and the array length. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.ShaFiniteness.Terminal
namespace Tame.Table.Packet
open Tame.Switch
noncomputable section
variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {V F : Type} [Fintype V] {w : V → ℝ} [FlagTheory.{1}]
  (u : Ops.Site w F) {p : Reg (s.P N l)} {y : Reg (Positions l)}
  (hpy : Disjoint p.bits y.bits) (i j : t.I) (f : Mask t.H)
  (a : Fin N) (h : ℝ)

def branch (b : Bool) : u.X :=
  branchTest (u := u) (p := p) (y := y) i j f h a (if b then 1 else 0)

theorem branch_false :
    branch u (p := p) (y := y) i j f a h false =
      test (u := u) (p := p) i j f h (a.val+1) :=
  zero_branch i j f h a

include hpy in
theorem tail_step (hl : 0 < l) (b : Bool) :
    let x := branch u (p := p) (y := y) i j f a h b
    dist x (trim (test (u := u) (p := p) i j f h a.val) x) ≤ tail := by
  let r := fun k => symbols i (p k) a + (if b then (1:Bit) else 0) • y k
  have hr : Balanced r := by
    cases b with
    | false =>
      simpa only [r, Bool.false_eq_true, ite_false,zero_smul,add_zero] using
        (show Balanced (fun k => symbols i (p k) a) from
          (symbols_balanced i j f p.balanced).snd.apply a)
    | true =>
      simpa only [r,ite_true,one_smul] using
        (Prefix.masked (u := u) hpy (fun j => symbols i j a)).1
  have hc := (u.meter.ch_read hr (dependsOn_univ _)).dil (scaleOf l)
  intro x
  unfold x branch branchTest
  rw [dil_cadd]
  exact Assembly.dist_trim_le u _ hc (position_unit (u := u) hl hr)

end
end Tame.Table.Packet
