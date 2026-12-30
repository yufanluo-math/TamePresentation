module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/- The uniformity argument. This file proves implications between
explicit scalar hypotheses. It does not import the arithmetic library. -/
@[expose] public section

namespace Harbater
set_option autoImplicit false

/-- Restriction to two directions of the rectangle Euler polynomial.
The arbitrary terms e, c₁, c₂ are the old energy and the two
polarizations against the old twist. -/
def rr (r a b e μ₁ ν₁ μ₂ ν₂ c₁ c₂ e₁ e₂ c₁₂ x y : ℝ) :=
  r * ((a-x*μ₁-y*μ₂) * (b-x*ν₁-y*ν₂) -
    (e+x*c₁+y*c₂+x^2*e₁+y^2*e₂+x*y*c₁₂))

theorem contactPrice (r a b e μ₁ ν₁ μ₂ ν₂ c₁ c₂ e₁ e₂ c₁₂ δ : ℝ) :
    let H := rr r a b e μ₁ ν₁ μ₂ ν₂ c₁ c₂ e₁ e₂ c₁₂
    H 0 0 - H δ 0 - H 0 δ + H δ δ = r*(μ₁*ν₂+ν₁*μ₂-c₁₂)*δ^2 := by
  dsimp [rr]
  ring

variable {I : Type*} [DecidableEq I]

/-- Aggregate a finite collection at a single step. K can be arbitrary
and can depend on the entire finite group. -/
theorem oneStep (K : Finset I → I → ℝ) (s : Finset I) :
    ∃ B : ℝ, 0 ≤ B ∧
    ∀ (w : Finset I → ℝ) (δ : ℝ), w ∅ = 0 →
      (∀ t ⊆ s, ∀ i ∈ s, i ∉ t →
        w t + w {i} ≤ w (insert i t) + K t i * δ^2) →
      ∑ i ∈ s, w {i} ≤ w s + B * δ^2 := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, le_rfl, fun w _ h _ => by simp [h]⟩
  | @insert i s hni ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨B + |K s i|, add_nonneg hB (abs_nonneg _), ?_⟩
    intro w δ h0 hstep
    have sub : s ⊆ insert i s := Finset.subset_insert _ _
    have old := h w δ h0 (fun t ht j hj => hstep t (ht.trans sub) j (sub hj))
    have inc := hstep s sub i (Finset.mem_insert_self _ _) hni
    have bigger := mul_le_mul_of_nonneg_right (le_abs_self (K s i)) (sq_nonneg δ)
    rw [Finset.sum_insert hni]
    linarith

/-- The number of pieces and the error coefficients may depend on
the finite layer. The functions w and h, in particular the widened
rectangle, may also change with the mesh. Only the bounds c, v
and the coefficients K are held fixed in this limit. -/
theorem meshLimit (K : Finset I → I → ℝ) (s : Finset I) (N : ℕ) (c v : ℝ)
    (mesh : ∀ M : ℕ, N < M →
      ∃ (w : ℕ → Finset I → ℝ) (h : ℕ → ℝ),
      c ≤ ∑ k ∈ Finset.range M, ∑ i ∈ s, w k {i} ∧ h 0 ≤ v ∧ 0 ≤ h M ∧
      ∀ k < M, w k ∅ = 0 ∧ w k s = h k - h (k+1) ∧
        ∀ t ⊆ s, ∀ i ∈ s, i ∉ t →
        w k t + w k {i} ≤ w k (insert i t) + K t i * (1/(M:ℝ))^2) :
    c ≤ v := by
  obtain ⟨B,hB,one⟩ := oneStep K s
  by_contra h
  have hp : 0 < c-v := sub_pos.mpr (lt_of_not_ge h)
  obtain ⟨M,hM⟩ := exists_nat_gt (max (N : ℝ) (B / (c-v)))
  have hm : (N:ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
  have hmn : N < M := by exact_mod_cast hm
  have mp : 0 < (M:ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) hm
  have small : B / (M : ℝ) < c-v :=
    (div_lt_iff₀ mp).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hp).mp (lt_of_le_of_lt (le_max_right _ _) hM))
  obtain ⟨w,H,hw,hv,hn,steps⟩ := mesh M hmn
  have compare : c ≤ ∑ k ∈ Finset.range M, ((H k-H (k+1)) + B*(1/(M:ℝ))^2) := by
    apply hw.trans
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨hz,he,hs⟩ := steps k (Finset.mem_range.mp hk)
    rw [← he]
    exact one (w k) _ hz hs
  rw [Finset.sum_add_distrib, Finset.sum_range_sub', Finset.sum_const,
      Finset.card_range,nsmul_eq_mul] at compare
  have calcM : (M:ℝ)*(B*(1/(M:ℝ))^2) = B / M := by field_simp
  rw [calcM] at compare
  linarith

/-- Upper bound on the cost in the leaf coordinate. At most e labels
are present at a time, and the similarity uses the reciprocal index. -/
theorem cancellation (e x u t : ℝ) (he : 0 < e) :
    e * ((x/e * Real.exp (-t)) * (Real.exp t * u)) = x*u := by
  rw [Real.exp_neg]
  have h := Real.exp_pos t
  field_simp

theorem smallPrime (x n : ℝ) (hn : 0 < n) (hxn : x ≤ n) :
    8/n * (x + n) ≤ 16 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  linarith

theorem largePrime (x n : ℝ) (hn : 0 < n) (hxn : n ≤ x) :
    2 + 24*(8*x/n) ≤ (194/n)*x := by
  field_simp
  linarith

/-- The root guard is only charged at the archimedean place. -/
theorem amplification (a K : ℝ) (hK : 0 ≤ K) (ha : 16*(8+K) ≤ a) :
    8+2*Real.exp (-4)*(2*a+K) ≤ a/2 := by
  have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h4 : 16 ≤ Real.exp 4 := by
    have b := pow_le_pow_left₀ (by norm_num) h1 4
    rw [← Real.exp_nat_mul] at b
    norm_num at b
    exact b
  have h : Real.exp (-4) ≤ 1/16 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*a+K by linarith)
  linarith

/-- Final bookkeeping with S the prime support, Q the remaining large
primes, T the small primes together with 3, and b the fixed cost
including the crown bound and the archimedean contribution. -/
theorem quantitative (S Q T : Finset ℕ) (n b d : ℝ) (k : ℕ → ℝ)
    (nz : ∀ p ∈ S, p ≠ 0) (hn : 0 < n) (sub : Q ⊆ S)
    (small : (T.card : ℝ) ≤ Real.exp n + 1) (low : ∀ p ∈ T, k p ≤ 16)
    (high : ∀ p ∈ Q, n ≤ Real.log p ∧ k p ≤ 8*Real.log p/n)
    (price : d ≤ b + (∑ p ∈ T, (2+24*k p)) + ∑ p ∈ Q, (2+24*k p)) :
    d ≤ (194/n)*Real.log (∏ p ∈ S, (p : ℝ)) + b + 386*(Real.exp n + 1) := by
  have hs : ∑ p ∈ T, (2+24*k p) ≤ ∑ _ ∈ T, (386:ℝ) :=
    Finset.sum_le_sum (fun p hp => by linarith [low p hp])
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hl : ∑ p ∈ Q, (2+24*k p) ≤ ∑ p ∈ Q, ((194/n)*Real.log p) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨h1,h2⟩ := high p hp
    linarith [largePrime (Real.log p) n hn h1]
  rw [← Finset.mul_sum] at hl
  have hsub : ∑ p ∈ Q, Real.log p ≤ ∑ p ∈ S, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => Real.log_natCast_nonneg p)
  have hl' := hl.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
  rw [Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (nz p hp))]
  linarith

/-- Harbater's leading coefficient, under the displayed cost bounds. -/
theorem coefficientOne (S Q T : Finset ℕ) (b d : ℝ) (k : ℕ → ℝ)
    (nz : ∀ p ∈ S, p ≠ 0) (sub : Q ⊆ S)
    (small : (T.card : ℝ) ≤ Real.exp 194 + 1) (low : ∀ p ∈ T, k p ≤ 16)
    (high : ∀ p ∈ Q, 194 ≤ Real.log p ∧ k p ≤ 8*Real.log p/194)
    (price : d ≤ b + (∑ p ∈ T, (2+24*k p)) + ∑ p ∈ Q, (2+24*k p)) :
    d ≤ Real.log (∏ p ∈ S, (p : ℝ)) + (b + 386*(Real.exp 194 + 1)) := by
  have ht := quantitative S Q T 194 b d k nz (by norm_num) sub small low high price
  rw [div_self (by norm_num : (194:ℝ) ≠ 0), one_mul, add_assoc] at ht
  exact ht

#print axioms contactPrice
#print axioms oneStep
#print axioms smallPrime
#print axioms largePrime
#print axioms coefficientOne
#print axioms meshLimit
#print axioms cancellation
#print axioms amplification
#print axioms quantitative
end Harbater
