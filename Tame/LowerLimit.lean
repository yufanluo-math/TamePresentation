module
public import Tame.FamilyLower

@[expose] public section

/-! The limit in the lower comparison exists. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology
namespace Tame.Table.Packet
open Tame.Polar Tame.Dyadic Tame.Comparison
noncomputable section
variable {t : Table} {ξ : ℝ} {s : Packet t ξ} {V F : Type} [Fintype V] {w : V → ℝ}
  [FlagTheory.{1}] {u : Ops.Site w F} (T : TensorModel u) {N l : ℕ}
  (g : V → t.Γ) {p : Reg (s.P N l)} {y : Reg (Positions l)}
  (hpy : Disjoint p.bits y.bits) (i j : t.I) (f : Mask t.H) {α h : ℝ}

def familySlope (α h : ℝ) : ℝ :=
  let z := family T g hpy i j f α h
  (z.B (z.T N) - z.B (z.T 0)) / N

theorem slope_converges (ha : 0 < α) :
    ∃ L : ℝ, Tendsto (familySlope T g hpy i j f α) atTop (𝓝 L) := by
  have hb := symbols_balanced (s := s) i j f p.balanced
  have ho : pair (Dread u.meter p i j f) (Sread u.meter p i) = 0 :=
    u.meter.pair_read_zero (r := fun a => pads i j f s.code (p a))
      (s := fun a => symbols i (p a)) hb
  obtain ⟨L,hL,_⟩ := direction (psi T g (p.prod y hpy)) _ _ ho (zero_le_one' ℝ)
  refine ⟨_,((hL.const_mul (α * scaleOf l * scaleOf l)).div_const (N : ℝ)).congr ?_⟩
  exact (fun a => congrArg (fun x : ℝ => x / (N : ℝ))
    (test_difference T g hpy i j f ha a).symm)

theorem lower_liminf [NeZero N] (hw : Weights w) (hl : 0 < l) (ha : 0 < α)
    (hg : Gain T g p i j f) :
    (-α) * t.θ - s.penalty α l ≤ liminf (familySlope T g hpy i j f α) atTop := by
  obtain ⟨L,hL⟩ := slope_converges T g hpy i j f ha
  rw [hL.liminf_eq]
  have ht := hL.add ((tendsto_const_nhds (x := α)).div_atTop
    (tendsto_id.atTop_mul_const (by norm_num : (0:ℝ) < 2)))
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
  have e : α ≤ α / (2*h) * (2*h) := le_of_eq (div_mul_cancel₀ _ (by positivity)).symm
  simp only [id_eq,mul_comm h 2]
  exact lower T g hpy i j f hw hl ha hg hh e

end
end Tame.Table.Packet
