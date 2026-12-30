module
public import Tame.NormalClosure
public import Tame.Schreier
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
Theorem A from the finite rank estimate of Theorem B. This is a mathematical
implication with an explicit premise, not a proof of that premise.
-/
open Module Real

namespace Tame
universe u

def RankEstimate (C : ℝ) : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L],
    (Group.rank Gal(L/ℚ) : ℝ) ≤ 3 + C * (1 + rootLog L)

theorem log_supportProduct {K : Type*} [Field K] [NumberField K]
    (S : Finset (PrimePlace K)) :
    log (supportProduct S) = ∑ p ∈ rationalSupport S, log p := by
  unfold supportProduct
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hp
  exact Nat.cast_ne_zero.mpr (residualPrime_prime v).ne_zero

theorem predecessor_bound {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : (d : ℝ) ≤ 3 + c) :
    ((d - 1 : ℕ) : ℝ) ≤ 2 + c := by
  cases d with
  | zero => simp only [Nat.zero_sub, Nat.cast_zero]; linarith
  | succ d =>
    rw [Nat.succ_sub_one]
    rw [Nat.cast_succ] at h
    linarith

variable (K : Type u) [Field K] [NumberField K] (S : Finset (PrimePlace K))

noncomputable def rankCap (C : ℝ) : ℝ :=
  1 + finrank ℚ K * (2 + C * (1 + rootLog (absoluteClosure K) +
    ∑ p ∈ rationalSupport S, log p))

theorem composite_rank_bound {C : ℝ} (hC : 0 ≤ C) (h : RankEstimate.{u} C)
    (s : Finset (TameLayer K S)) :
    (Group.rank Gal(composite K S s/K) : ℝ) ≤ rankCap K S C := by
  let E := composite K S s
  have : NumberField E := NumberField.of_module_finite K _
  let L := absoluteClosure E
  have ht : TameOver K E (supportProduct S) := composite_tameOver K S s
  have hd : rootLog L ≤ rootLog (absoluteClosure K) + log (supportProduct S) :=
    absoluteClosure_bound (supportProduct_pos S) ht
  have hs : Group.rank Gal(E/K) ≤ 1 + finrank ℚ K * (Group.rank Gal(L/ℚ) - 1) :=
    rank_schreier_tower K E L
  have hp := predecessor_bound (mul_nonneg hC (add_nonneg zero_le_one (rootLog_nonneg L))) (h L)
  change (Group.rank Gal(E/K) : ℝ) ≤ _
  unfold rankCap
  rw [← log_supportProduct]
  refine (Nat.cast_le.mpr hs).trans ?_
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul]
  have he : 1 + rootLog L ≤ 1 + rootLog (absoluteClosure K) + log (supportProduct S) := by
    linarith
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (hp.trans (add_le_add_right (mul_le_mul_of_nonneg_left he hC) _)) (Nat.cast_nonneg _)) _

theorem tame_generated_of_rank_estimate {C : ℝ} (hC : 0 ≤ C) (h : RankEstimate.{u} C) :
    GeneratedBy (Gtame K S) ⌈rankCap K S C⌉₊ := by
  apply (tame_iff_composites K S _).mpr
  intro s
  exact (Nat.cast_le (α := ℝ)).mp
    ((composite_rank_bound K S hC h s).trans (Nat.le_ceil _))

theorem tame_of_rank_estimate {C : ℝ} (hC : 0 ≤ C) (h : RankEstimate.{u} C) :
    TopologicallyFG (Gtame K S) :=
  ⟨_, tame_generated_of_rank_estimate K S hC h⟩

end Tame
