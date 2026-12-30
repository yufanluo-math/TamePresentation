/- Adapted from OpenAI Math, ShaFiniteness/Thermal/Prediction/Signal.lean, Apache-2.0.
   Revision 25d68c071b48. Modified to use the fixed-cardinality parameters
   of Tame.SharpCore. See verification/OPENAI-LICENSE. -/
module
public import Tame.SharpMixCell
public import Tame.SharpRootTransfer
public import Tame.SharpPathSort
public import Tame.SharpPathBox

@[expose] public section

/-!
## Exact interpolated probe tracks and leg regrets
-/

section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FixedPacking.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Tune} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)

variable (i : ι)

def target (z : ℝ) := r.gate n (cut (D.blendFlag i) z)

lemma target_low {z} (hz : z < -(2*M p)) : r.target n i z = ⊤ := by
  rw [target, (D.chord_bound i).cut_top (by linarith [M_pos p])]
  exact r.gate_top n

lemma target_high {z} (hz : 2*M p < z) : r.target n i z = ⊥ := by
  rw [target, (D.chord_bound i).cut_bot (by linarith [M_pos p])]
  exact r.gate_bot n

def signal : Track r.Tan where
  atZ := r.target n i
  anti _ _ h := r.gate_mono n (antitone_cut _ h)
  finite := (Set.Finite.image (r.gate n) (D.chord_step i)).subset
    (by rintro _ ⟨z,rfl⟩; exact ⟨_,⟨z,rfl⟩,rfl⟩)
  low := (eventually_lt_atBot _).mono fun _ => r.target_low n _
  high := (eventually_gt_atTop _).mono fun _ => r.target_high n _

lemma signal_box : Boxed p (r.signal n i) where
  lo := r.target_low n _
  hi := r.target_high n _

lemma miss_signal (z) : r.miss n i z (r.signal n i z) = 0 := r.hit n i z

variable [Nonempty ι]

lemma miss_sorts : Sorts (r.ν (some i)) (r.miss n i) where
  nn := r.miss_nn n i
  cont x := (continuous_const.add (continuous_id.mul continuous_const)).add
    (r.priceAt_continuous _)
  sub := r.miss_sub n i
  slope := by intros; unfold miss; ring
  low := (r.signal n i).low.mono fun z h => h ▸ r.miss_signal n i z
  high := (r.signal n i).high.mono fun z h => h ▸ r.miss_signal n i z

/-- Average miss. -/
def penalty (z : ℝ) (x : r.Tan) := 𝔼 j, r.miss n j z x

lemma error_signal (X) {t} (ht : 0 < t) :
    error (r.ν (some i)) X (r.signal n i) ≤
      2*t * (r.ν (some i)) ⊤ + (2/t) * (∫ z, r.miss n i z (X z)) := by
  simpa [miss_signal] using (r.miss_sorts n i).bound X (r.signal n i) ht

omit [Nonempty ι] in
lemma penalty_out {X} (bx : Boxed p X) {z} (hz : z ∉ strip p) :
    r.penalty n z (X z) = 0 := by
  have h (j) : r.miss n j z (X z) = 0 := by
    rw [bx.agree (r.signal_box n j) hz, miss_signal]
  simp [penalty, h]

lemma penalty_eq (z x) :
    r.penalty n z x = (N ι / ρ p) * r.h x -
      (ρ p * r.voices n 1 x + θ p * r.legRoot n x) + z * r.ν none x + r.call 1 z := by
  simp [penalty, miss, blend, voices, legRoot, priceAt, call, E_run, Finset.expect_add_distrib,
    Finset.expect_sub_distrib, ← Finset.mul_expect, ν_avg]

lemma int_penalty (X : Track r.Tan) : Integrable fun z => r.penalty n z (X z) := by
  simp only [penalty, Finset.expect, NNRat.smul_def]
  exact (integrable_finsetSum _ fun i _ => (r.miss_sorts n i).integrable X).const_mul _

lemma error_mean (X) {t} (ht : 0 < t) :
    (𝔼 i, error (r.ν (some i)) X (r.signal n i)) ≤
      2*t + (2/t) * (∫ z, r.penalty n z (X z)) := by
  apply (avg_le fun i => r.error_signal n i X ht).trans_eq
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect, ν_avg, ν_total, mul_one]
  simp only [penalty, Finset.expect, NNRat.smul_def]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (r.miss_sorts n i).integrable X)]

end OAI.NumberTheory.ShaFiniteness.FixedPacking.Frame
