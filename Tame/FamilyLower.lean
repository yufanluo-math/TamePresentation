module
public import Tame.ActualTests

@[expose] public section

/-! The finite lower bound for the same family that occurs in the
simultaneous comparison. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology
namespace Tame.Table.Packet
open Tame.Polar Tame.Dyadic Tame.Comparison
noncomputable section
variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {V F : Type} [Fintype V] {w : V → ℝ}
  [FlagTheory.{1}] {u : Ops.Site w F} (T : TensorModel u) {N l : ℕ}
  (g : V → t.Γ) {p : Reg (s.P N l)} {y : Reg (Positions l)}
  (hpy : Disjoint p.bits y.bits) (i j : t.I) (f : Mask t.H) {α h : ℝ}

theorem test_difference (ha : 0 < α) (h : ℝ) :
    let z := family T g hpy i j f α h
    z.B (z.T N) - z.B (z.T 0) =
      (α * scaleOf l) * scaleOf l *
        increment (psi T g (p.prod y hpy)) (Dread u.meter p i j f) (Sread u.meter p i) h := by
  have hb := symbols_balanced (s := s) i j f p.balanced
  dsimp only [family,center,test,Apath]
  rw [Prefix.path_last u.meter hb,Prefix.path_zero]
  have hr := mul_nonneg ha.le (scale_nn l)
  rw [pair_dil_left hr,pair_dil_left hr,pair_dil_right (scale_nn l),pair_dil_right (scale_nn l)]
  unfold increment Dread Sread
  ring

def penalty (s : Packet t ξ) (α : ℝ) (l : ℕ) := 2 * α * √(log (Nat.card s.Out) / entropy l)

theorem lower [NeZero N] (hw : Weights w) (hl : 0 < l) (ha : 0 < α)
    (hg : Gain T g p i j f) {δ : ℝ} (hh : 0 < h) (hd : α ≤ δ * (2*h)) :
    let z := family T g hpy i j f α h
    (-α) * t.θ - s.penalty α l ≤ (z.B (z.T N) - z.B (z.T 0)) / N + δ := by
  intro z
  have he := test_difference T g hpy i j f ha h
  change z.B (z.T N) - z.B (z.T 0) = _ at he
  rw [he]
  exact normalize_lower (Nat.cast_pos.mpr (NeZero.pos N)) (positions_pos hl) ha hh hd
    (raw_lower T g p hw hpy hg hh)

omit [FlagTheory] in
theorem entropy_top : Tendsto entropy atTop atTop := by
  have e : entropy = (fun l : ℕ => (l:ℝ) * log 2) := by
    funext l
    rw [entropy,positions_card,Nat.cast_pow,log_pow,Nat.cast_ofNat]
  rw [e]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (log_pos (by norm_num))

omit [FlagTheory] in
theorem penalty_small (s : Packet t ξ) (α : ℝ) :
    ∀ᶠ l in atTop, s.penalty α l ≤ 1/1000 := by
  have h := (tendsto_const_nhds (x := 2*α)).mul
    ((tendsto_const_nhds (x := log (Nat.card s.Out))).div_atTop entropy_top).sqrt
  rw [sqrt_zero,mul_zero] at h
  exact h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/1000))

end
end Tame.Table.Packet
