module
public import Tame.RegisterSum
public import Tame.ShiftIncrement
public import Tame.ArrayBounds

@[expose] public section

/-! Mean of translated readings before and after replacing a letter at
the common position. The amplified symbol alphabet is kept explicit. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Table.Packet
open Tame.Polar Tame.Switch Tame.Dyadic
noncomputable section
variable {t : Table} {ξ : ℝ} (s : Packet t ξ) {N l : ℕ}

abbrev Joint (N l : ℕ) := Fin N → Positions l

theorem joint_log (N l : ℕ) :
    log (Nat.card (Joint N l)) = (N : ℝ) * log (Nat.card (Positions l)) := by
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,log_pow]

theorem positions_pos {l : ℕ} (hl : 0 < l) : 0 < log (Nat.card (Positions l)) := by
  apply log_pos
  rw [positions_card]
  exact_mod_cast one_lt_pow₀ (by decide : 1 < (2:ℕ)) hl.ne'

theorem bStar_nonneg (N : ℕ) : 0 ≤ s.bStar N := by
  unfold bStar
  refine mul_nonneg (by positivity) (log_nonneg ?_)
  rw [s.out_size]
  exact_mod_cast Nat.one_le_pow _ _ (by decide)

variable {V F : Type} [Fintype V] {w : V → ℝ} [FlagTheory.{1}]
  {u : Ops.Site w F} (T : TensorModel u) {s}
  {p : Reg (s.P N l)} {y : Reg (Positions l)} (hpy : Disjoint p.bits y.bits)
  (g : V → t.Γ)

def Q (u : Ops.Site w F) (r : Reg (s.U N l)) (g : t.Γ) : u.X :=
  subtract u.meter r (u.meter.read (fun i => s.fresh g (r i)))

def Q₀ (u : Ops.Site w F) (p : Reg (s.P N l)) (g : t.Γ) : u.X :=
  subtract u.meter p (u.meter.read (fun i => s.old g (p i)))

include T in
theorem replace_Q [NeZero N] (g : t.Γ) :
    dist (Q u (p.prod y hpy) g) (Q₀ u p g) ≤ 2 * √(s.bStar N) := by
  have he := subtract_append T hpy (old_balanced g p.balanced)
  have hr := s.replace_bound T.tensor g (p.prod y hpy)
  rw [u.normalized,one_mul] at hr
  unfold Q Q₀
  rw [← he]
  exact le_trans (dist_cadd_le _ _ _ _) (by rw [dist_self,add_zero];exact hr)

def psi (T : TensorModel u) (g : V → t.Γ) (r : Reg (s.U N l)) : u.X :=
  T.phi (fun v => Q u r (g v))

def psi₀ (T : TensorModel u) (g : V → t.Γ) (p : Reg (s.P N l)) : u.X :=
  T.phi (fun v => Q₀ u p (g v))

theorem replace_psi [NeZero N] (hw : Weights w) :
    dist (psi T g (p.prod y hpy)) (psi₀ T g p) ≤ 2 * √(s.bStar N) :=
  le_trans (T.law.lip _ _) (hw.uniform (fun v => replace_Q T hpy (g v)))

end
end Tame.Table.Packet
