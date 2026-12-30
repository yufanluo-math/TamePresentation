/- Adapted from OpenAI Math, ShaFiniteness/Thermal/Response/Limit.lean, Apache-2.0.
   Revision 25d68c071b48. Modified to use the fixed-cardinality parameters
   of Tame.SharpCore. See verification/OPENAI-LICENSE. -/
module
public import Tame.SharpRootLeg
public import Tame.SharpRegretBasic
public import Tame.SharpInterpolate

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FixedPacking.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Tune} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)

lemma rootLeg_sub [Nonempty ι] (i : ι) :
    Submod (fun x => (N ι / ρ p) * r.h x - r.Z n (some i) 1 x) := by
  classical
  let X j := if j = i then D.probe none else 0
  have hx (j) : Capped (X j) := by
    unfold X
    split
    · exact D.probe_cap _
    · exact capped_zero
  have e (x) : N ι * (𝔼 j, r.resp n (some j) 1 (X j) x) = r.Z n (some i) 1 x := by
    rw [N_mul_avg, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [X, Z]
    · intro j _ h
      simp [X, h]
  intro x y
  have h := r.shock_sub n one_pos capped_zero hx x y
  simp only [div_one, resp_zero, mul_zero, sub_zero] at h
  simp only [← e]
  have t := ρ_pos p
  have := N_pos ι
  field_simp
  linear_combination h


variable (i : ι)

def blend (x : r.Tan) := ρ p * r.P n (some i) 1 x + θ p * r.Z n (some i) 1 x

def priceAt (z : ℝ) :=
  r.ν (some i) ⊤ * D.law (some i) (fun w => max (D.switch 1 w - z) 0)

def miss (z : ℝ) (x : r.Tan) :=
  (N ι / ρ p) * r.h x - r.blend n i x + z * r.ν (some i) x + r.priceAt i z

lemma priceAt_continuous : Continuous (r.priceAt i) :=
  continuous_const.mul ((D.law (some i)).continuous fun _ =>
    (continuous_const.sub continuous_id).max continuous_const)

lemma miss_sub [Nonempty ι] (z) : Submod (r.miss n i z) := by
  intro x y
  unfold miss blend
  have := ρ_pos p
  have := θ_pos p
  linear_combination ρ p * r.one_sub n i x y + θ p * r.rootLeg_sub n i x y +
    z * (r.ν (some i)).add x y -
    ((N ι / ρ p) * (r.h (x ⊓ y) + r.h (x ⊔ y) - r.h x - r.h y)) * ρ_add_θ p

lemma hit (z) : r.miss n i z (r.gate n (cut (D.blendFlag i) z)) = 0 := by
  have t := (D.reads_chord i).ind_cut z
  have s := D.chord_lives i z
  have e := t.law.trans (len_ind _)
  rw [miss, h_gate, mul_zero, zero_sub, blend, r.P_gate n _ one_pos s t,
    r.Z_gate n _ one_pos s t, r.ν_gate n _ s, ← e, priceAt,
    mul_left_comm (ρ p), mul_left_comm (θ p), mul_left_comm z,
    ← mul_add, neg_add_eq_sub, ← mul_sub, ← mul_add, ← Read.mul, ← Read.mul, ← Read.mul,
    ← Read.add, ← Read.sub, ← Read.add]
  apply mul_eq_zero_of_right
  refine (Read.congr _ ?_).trans (D.law (some i)).zero
  intro w
  rw [Input.switch, one_mul]
  split
  · rename_i h
    rw [max_eq_left (sub_nonneg.mpr h)]
    ring
  · rename_i h
    rw [max_eq_right (sub_nonpos.mpr (not_le.mp h).le)]
    ring

@[simp] lemma miss_bot (z) : r.miss n i z ⊥ = r.priceAt i z := by
  simp [miss, blend]


end OAI.NumberTheory.ShaFiniteness.FixedPacking.Frame
