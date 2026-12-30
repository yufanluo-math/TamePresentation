module
public import Harbater.Records
public import Harbater.Allocate
public import Harbater.Reduction

@[expose] public noncomputable section
namespace Harbater
open Tame Real NumberField
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Window Filter Guard
variable {F E : Level} {m n : ℕ} {S : Support}

variable {A : ℝ} [Algebra F E] [IsGalois F E]

lemma ground_count_nat (hm : Threshold F m) (hn : m ≤ n) (hp : 0 < n)
    (ht : TameOver F E (supportProduct S)) (hA : 1 ≤ A) (ha : PlainMargin A) :
    Lifting.LogBound E.G (194/n * size S + (multiplier A + 774 + overhead F m) * exp (2*(n:ℝ))) := by
  intro G _ _ ρ
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hp
  let T := marks n S
  let b := multiplier A * exp (2*(n:ℝ)) + ∑ p ∈ T, 24 * charge n p
  have he : ((↑(∑ p, slotsAt F m T p) : ℝ) + b) ≤
      194/n * size S + (multiplier A + 774 + overhead F m) * exp (2*(n:ℝ)) := by
    have s : (↑(∑ p, slotsAt F m T p) : ℝ) ≤
        (overhead F m : ℝ) + 2*((T.card:ℝ)+1) := by exact_mod_cast slots_sum F m T
    have q : ∑ p ∈ T, (2 + 24 * charge n p) ≤
        (194/n) * size S + 386 * (exp n + 1) := sum_charges S hn'
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at q
    unfold b
    have h₁ := exp_le_exp.mpr (show (n:ℝ) ≤ 2*n by linarith)
    have h₂ := one_le_exp_iff.mpr (show (0:ℝ) ≤ 2*n by linarith)
    have h₃ := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (overhead F m)) h₂
    linarith only [s,q,h₁,h₂,h₃]
  refine le_trans ((groundPoints hm ht T).counting ρ (b := b) ?_)
    (mul_le_mul_of_nonneg_right he (log_natCast_nonneg _))
  intro C _ _ z
  cases subsingleton_or_nontrivial G with
  | inl hs =>
    have : Subsingleton C := z.separate.subsingleton
    simp
  | inr hG =>
    have f := hm.funded hn ht
    exact realized hA ha hp (setup_at hp f) (fun _ _ _ _ => grows hp f)
      (sufficient_allot hp S E) z

def GroundCount (F : Level) (B : ℝ) : Prop :=
  ∀ (E : Level) [Algebra F E] [IsGalois F E] (S : Support),
    TameOver F E (supportProduct S) → ∀ n : ℝ, 1 ≤ n →
    Lifting.LogBound E.G (194/n * size S + B * exp (2*n))

theorem ground_count (F : Level) : ∃ B : ℝ, 0 ≤ B ∧ GroundCount F B := by
  obtain ⟨m,hm⟩ := threshold_exists F
  obtain ⟨A,hA,ha⟩ := plain_margin
  have hpos := multiplier_nn hA
  let C := multiplier A + 774 + overhead F m
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C * exp (2*((m:ℝ)+1)), by positivity, ?_⟩
  intro L _ _ U ht t ht' G _ _ ρ
  have hp : 0 < t := by linarith
  let j := m + ⌈t⌉₊
  have hj : m ≤ j := Nat.le_add_right ..
  have hs : t ≤ (j:ℝ) := (Nat.le_ceil t).trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  have he : (j:ℝ) < m + (t+1) := by
    rw [show j = _ from rfl,Nat.cast_add]
    exact add_lt_add_right (Nat.ceil_lt_add_one hp.le) _
  have hS := size_nonneg U
  refine (ground_count_nat hm hj (Nat.cast_pos.mp (hp.trans_le hs)) ht hA ha G ρ).trans ?_
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hp hs) hS
  · rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hc

#print axioms ground_count_nat
#print axioms ground_count

end Harbater
