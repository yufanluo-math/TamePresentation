module
public import Tame.CommonPair

@[expose] public section

/-! The lower estimate before normalization, with no limiting operation. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Table.Packet
open Tame.Polar Tame.Dyadic
noncomputable section

def entropy (l : ℕ) := log (Nat.card (Positions l))

variable {t : Table} {ξ : ℝ} {s : Packet t ξ}
  {V F : Type} [Fintype V] {w : V → ℝ} [FlagTheory.{1}]
  {u : Ops.Site w F} (T : TensorModel u)
  {N l : ℕ} (g : V → t.Γ) (p : Reg (s.P N l))

def Dread {X : Type*} [Flags X] (m : Meter X) (p : Reg (s.P N l)) (i j : t.I) (f : Mask t.H) :=
  m.read (fun a => pads i j f s.code (p a))

def Sread {X : Type*} [Flags X] (m : Meter X) (p : Reg (s.P N l)) (i : t.I) :=
  m.read (fun a => symbols i (p a))

theorem symbols_size (i j : t.I) (f : Mask t.H) :
    size (Sread u.meter p i) = √((N:ℝ) * entropy l) := by
  have hs := symbols_balanced (s := s) i j f p.balanced
  have he := u.meter.size_read_sq (r := fun a => symbols i (p a)) hs.snd
  rw [u.normalized,one_mul,joint_log] at he
  rw [← show size (Sread u.meter p i)^2 = N * entropy l from he,sqrt_sq (size_nonneg _)]

theorem raw_lower [NeZero N] (hw : Weights w) {y : Reg (Positions l)}
    (hpy : Disjoint p.bits y.bits) {i j : t.I} {f : Mask t.H}
    (hg : Gain T g p i j f) {h : ℝ} (hh : 0 < h) :
    -(t.θ) * (N * entropy l) - (N * entropy l) / (2*h) -
      2 * √(s.bStar N) * √((N:ℝ) * entropy l) ≤
    increment (psi T g (p.prod y hpy)) (Dread u.meter p i j f) (Sread u.meter p i) h := by
  have hs := symbols_balanced (s := s) i j f p.balanced
  have he := shifted_prefix T hw p (fun v => s.old (g v))
    (fun v => old_balanced (g v) p.balanced) (pads i j f s.code) (symbols i) hs hh hg
  rw [show (1-t.θ)-1 = -t.θ by ring,joint_log] at he
  refine le_trans ?_ (increment_change _ (psi₀ T g p) _ _ _)
  apply sub_le_sub he
  rw [symbols_size (u := u) p i j f]
  exact mul_le_mul_of_nonneg_right (replace_psi T hpy g hw) (sqrt_nonneg _)

end
end Tame.Table.Packet
