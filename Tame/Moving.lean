module
public import Tame.PacketActions

@[expose] public section

/-! Fixed background and the two images of a switched test. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Table.Packet
open Tame.Polar Tame.Switch
noncomputable section
variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {N l : ℕ}
  {V F : Type} [Fintype V] {w : V → ℝ} [FlagTheory.{1}]
  {u : Ops.Site w F} (T : TensorModel u) (g : V → t.Γ)
  {p : Reg (s.P N l)} {y : Reg (Positions l)}
  (hpy : Disjoint p.bits y.bits) (i j : t.I) (f : Mask t.H)
  (a : Fin N) (σ : t.J)

theorem move_Q (c : t.Γ) :
    u.meter.act (move hpy i j f a σ) (Q u (p.prod y hpy) c) = Q u (p.prod y hpy) c :=
  Q_fixed u.meter (r := p.prod y hpy) c (change i j f a σ)
    (change_after i j f a σ (s.readOut c))

theorem center_fixed (α : ℝ) :
    u.meter.act (move hpy i j f a σ) (center T g hpy α) = center T g hpy α := by
  rw [center,act_scale,psi,← T.law.act]
  exact congrArg (fun x => dil _ (T.phi x)) (funext fun v => move_Q (u := u) hpy i j f a σ (g v))

theorem prior_invariant (h : ℝ) :
    u.meter.act (move hpy i j f a σ) (test (u := u) (p := p) i j f h a.val) =
      test (u := u) (p := p) i j f h a.val := by
  rw [test,act_scale,path_invariant]

theorem step_image (h : ℝ) {b : Bit} (hf : f 1 = 1) (hb : t.bit i j f σ = b) :
    u.meter.act (move hpy i j f a σ) (branchTest (u := u) (p := p) (y := y) i j f h a b) =
      test (u := u) (p := p) i j f h (a.val+1) := by
  rw [← zero_branch (u := u) (p := p) (y := y) i j f h a]
  unfold branchTest
  rw [act_scale,act_add,path_invariant,switched_read _ hpy i j f a σ hf hb]
  simp

theorem position_unit (hl : 0 < l) {r : TapeBits → Positions l} (hr : Balanced r) :
    size (dil (scaleOf l) (u.meter.read r)) = 1 := by
  rw [size_dil (scale_nn _),← sqrt_sq (size_nonneg (u.meter.read r)),
    u.meter.size_read_sq hr,u.normalized,one_mul,scaleOf,entropy,
    inv_mul_cancel₀ (sqrt_pos.mpr (positions_pos hl)).ne']

end
end Tame.Table.Packet
