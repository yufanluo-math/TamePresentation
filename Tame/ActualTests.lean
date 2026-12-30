module
public import Tame.KeySign
public import Tame.RawLower
public import Tame.ScaleLower

@[expose] public section

/-! The test family on the tensorized site. The order and indexing here
match the telescoping argument, with step a+1 indexed by a : Fin N. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real

namespace Tame.Table.Packet
open Tame.Polar Tame.Dyadic Tame.Comparison
noncomputable section

def scaleOf (l : ℕ) := (√(entropy l))⁻¹

theorem scale_nn (l : ℕ) : 0 ≤ scaleOf l := inv_nonneg.mpr (sqrt_nonneg _)

variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {V F : Type} [Fintype V] {w : V → ℝ}
  [FlagTheory.{1}] {u : Ops.Site w F} (T : TensorModel u) {N l : ℕ}
  (g : V → t.Γ) {p : Reg (s.P N l)} {y : Reg (Positions l)}
  (hpy : Disjoint p.bits y.bits) (i j : t.I) (f : Mask t.H) (α h : ℝ)

def Apath {X : Type*} [Flags X] (m : Meter X) (p : Reg (s.P N l))
    (i j : t.I) (f : Mask t.H) (h : ℝ) :=
  Prefix.path m (fun a => pads i j f s.code (p a)) (fun a => symbols i (p a)) h

def test (n : ℕ) : u.X := dil (scaleOf l) (Apath u.meter p i j f h n)

def branchTest (a : Fin N) (b : Bit) : u.X :=
  dil (scaleOf l) (cadd (Apath u.meter p i j f h a.val)
    (u.meter.read (fun w => symbols i (p w) a + b • y w)))

def minusTest (y : Reg (Positions l)) : u.X :=
  dil (scaleOf l) (neg u.meter y.bits)

def center : u.X := dil (α * scaleOf l) (psi T g (p.prod y hpy))

def family : Comparison.Family u.X where
  T := test (u := u) (p := p) i j f h
  D a := if ha : a < N then branchTest (u := u) (p := p) (y := y) i j f h ⟨a,ha⟩ 1 else 0
  S := minusTest (u := u) y
  B x := pair (center T g hpy α) x

theorem zero_branch (a : Fin N) :
    branchTest (u := u) (p := p) (y := y) i j f h a 0 =
      test (u := u) (p := p) i j f h (a.val+1) := by
  have hb := symbols_balanced (s := s) i j f p.balanced
  unfold branchTest test Apath
  simp only [zero_smul,add_zero,Prefix.path_succ u.meter hb h a]

include T hpy in
theorem sign (a : Fin N) :
    cadd (branchTest (u := u) (p := p) (y := y) i j f h a 1) (minusTest (u := u) y) =
      test (u := u) (p := p) i j f h a.val := by
  unfold branchTest minusTest test Apath
  rw [← dil_cadd]
  simp only [one_smul]
  exact congrArg (dil (scaleOf l))
    (Prefix.cancel T hpy (symbols_balanced i j f p.balanced) h a)

theorem signs (a : ℕ) (ha : a < N) :
    let z := family T g hpy i j f α h
    cadd (z.D a) z.S = z.T a := by
  simp only [family,dite_eq_left ha]
  exact sign T hpy i j f h ⟨a,ha⟩

theorem test_length (hl : 0 < l) :
    dist (test (u := u) (p := p) i j f h N) (test (u := u) (p := p) i j f h 0) = √(N:ℝ) := by
  have hb := symbols_balanced (s := s) i j f p.balanced
  have he : 0 < entropy l := positions_pos hl
  rw [test,test,dist_dil (scale_nn _),Apath,Prefix.path_length u.meter hb]
  change scaleOf l * size (Sread u.meter p i) = _
  rw [symbols_size (u := u) p i j f,scaleOf,sqrt_mul (by positivity : 0 ≤ (N:ℝ))]
  rw [mul_comm (√(N:ℝ)),inv_mul_cancel_left₀ (sqrt_pos.mpr he).ne']

end
end Tame.Table.Packet
