module
public import Harbater.Window

/-! Window profiles for arbitrary coefficients on a Galois group.
The derivative constant for the uncoloured sum is independent of that group. -/
@[expose] public section
noncomputable section
namespace Harbater.Window
open MeasureTheory Real
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (E : Level) (n : ℕ) (c : E.G → ℝ)

def sig (g : GQ) (t : ℝ) := exp (t/2) * (c (E.res g) * u n t)

lemma sig_decay (a : ℝ) : P1.HasDecay a (sig E n c) := by
  apply P1.HasDecay.of_compact
  · have eq : sig E n c = (fun g t => exp (t/2) * (c g * u n t)) ∘ E.res := rfl
    rw [eq]
    exact (Set.finite_range _).subset (Set.range_comp_subset_range ..)
  · intro g
    exact ((contDiff_id.div_const (2:ℝ)).exp).mul (contDiff_const.mul (u_smooth n))
  · intro g; exact (u_compact n).mul_left.mul_left

def band : Seam where
  toProfile := {
    toFun := fun z => c (E.res z.g) * u n z.t
    level' := ⟨E,fun {x y} h => congrArg (fun z : E.Time => c z.g * u n z.t) h⟩
    meas := fun g => (u_smooth n).continuous.measurable.const_mul (c (E.res g))
    tail := by
      refine ⟨1, by norm_num, P1.decayNorm 1 0 (sig E n c), fun z => ?_⟩
      exact (sig_decay E n c 1).le_norm_zero z.g z.t }
  smooth := ⟨1,by norm_num,sig_decay E n c 1⟩

@[simp] lemma band_apply (z) : band E n c z = c (E.res z.g) * u n z.t := rfl

lemma level : (band E n c).AtLevel E :=
  fun {_ _} h => congrArg (fun z : E.Time => c z.g * u n z.t) h

@[simp] lemma down (z : E.Time) : (band E n c).down E z = c z.g * u n z.t := by
  obtain ⟨z,rfl⟩ := E.surjective_resTime z
  exact (level E n c).down_resTime _

lemma compact : (band E n c).Compact := by
  refine ⟨4+n,fun z hz => ?_⟩
  have h := u_live (right_ne_zero_of_mul (show c (E.res z.g) * u n z.t ≠ 0 from hz))
  rw [abs_of_pos (show 0 < z.t by linarith)]
  exact h.2.le

lemma plain_level (F : Level) : (band E n 1).AtLevel F := by
  intro x y h
  simp only [band_apply,Pi.one_apply,one_mul]
  exact congrArg (fun z : F.Time => u n z.t) h

def base (_ : GQ) (t : ℝ) := exp (t/2) * φ t

lemma base_decay (a : ℝ) : P1.HasDecay a base := by
  apply P1.HasDecay.of_compact
  · exact Set.finite_range_const
  · intro g
    exact ((contDiff_id.div_const (2:ℝ)).exp).mul bump.contDiff_normed
  · intro g; exact bump.hasCompactSupport_normed.mul_left

def shift (i : ℕ) : GQ → ℝ → ℝ :=
  exp (off i / 2) • (fun g t => base g (t - off i))
lemma shift_decay (i : ℕ) (a : ℝ) : P1.HasDecay a (shift i) :=
  ((base_decay a).shift _).const_smul _

lemma plain_signal : (band E n 1).signal = (4/(n:ℝ)) • ∑ i ∈ Finset.range n, shift i := by
  funext g t
  change exp (t/2) * (1 * u n t) = _
  simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,one_mul,u]
  rw [mul_left_comm,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = exp (off i / 2) * (exp ((t - off i)/2) * φ (t - off i))
  rw [← mul_assoc, ← exp_add, show off i / 2 + (t-off i)/2 = t/2 by ring]

def C (k : ℕ) := 4 * P1.decayNorm (1/4) k base * exp 4
lemma C_nn (k : ℕ) : 0 ≤ C k :=
  mul_nonneg (mul_nonneg (by norm_num) (P1.decayNorm_nonneg ..)) (exp_nonneg _)

lemma plain_decayNorm (hn : 0 < n) (k : ℕ) :
    (band E n 1).decayNorm (1/4) k ≤ C k * exp n := by
  have h : ∀ i ∈ Finset.range n, P1.HasDecay (1/4) (shift i) := fun i _ => shift_decay i _
  have hh : ∀ i ∈ Finset.range n, P1.decayNorm (1/4) k (shift i) ≤
      exp (4+n) * P1.decayNorm (1/4) k base := by
    intro i hi
    have hi' : (i:ℝ) < n := by exact_mod_cast Finset.mem_range.mp hi
    refine (((base_decay (1/4)).shift (off i)).norm_const_smul (exp (off i / 2)) k).trans ?_
    rw [Real.norm_of_nonneg (exp_nonneg _)]
    refine (mul_le_mul_of_nonneg_left ((base_decay (1/4)).norm_shift (off i) k)
      (exp_nonneg _)).trans ?_
    rw [← mul_assoc,← exp_add,abs_of_pos (by norm_num : (0:ℝ) < 1/4),
      abs_of_pos (show 0 < off i by unfold off; positivity)]
    apply mul_le_mul_of_nonneg_right _ (P1.decayNorm_nonneg ..)
    apply exp_le_exp.mpr
    unfold off; linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [Profile.decayNorm,plain_signal]
  refine ((P1.HasDecay.sum h).norm_const_smul _ k).trans ?_
  rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 4/n)]
  refine (mul_le_mul_of_nonneg_left ((P1.HasDecay.norm_sum h k).trans (Finset.sum_le_sum hh))
    (by positivity : (0:ℝ) ≤ 4/n)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,
    div_mul_cancel₀ _ (by positivity),exp_add]
  unfold C
  ring

#print axioms plain_decayNorm
end Harbater.Window
