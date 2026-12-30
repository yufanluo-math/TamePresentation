module
public import Tame.ActualTests

@[expose] public section

/-! A finite set of tests permits choosing one prime, with a strict margin
in the Lipschitz bound. No compactness or choice of a subsequence is needed. -/
open Filter Real OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace Tame.Comparison
noncomputable section

variable {Q X Y : Type*}

theorem finite_tests (T D : ℕ → X) (S : X) (N : ℕ) : (tests T D S N).Finite := by
  apply ((Set.finite_singleton S).union
    (((Set.finite_Iic N).image T).union ((Set.finite_Iio N).image D))).subset
  rintro x (h|⟨n,hn,rfl⟩|⟨n,hn,rfl⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨n,hn,rfl⟩)
  · exact Or.inr (Or.inr ⟨n,hn,rfl⟩)

variable [Cone X] [Cone Y] {d : ℝ} {l : Filter Q}

structure Readout (R : Q → X → Y) (l : Filter Q) (d : ℝ) (A : Set X) : Prop where
  positive : 0 < d
  zero : ∀ q, R q 0 = 0
  asymptotic : ∀ x y, Tendsto (fun q => dist (R q x) (R q y)^2) l (𝓝 (d * dist x y ^ 2))
  exact_dist : ∀ q, ∀ x ∈ A, ∀ y ∈ A, dist (R q x) (R q y)^2 = d * dist x y ^ 2
  add : ∀ q, ∀ x ∈ A, ∀ y ∈ A, R q (cadd x y) = cadd (R q x) (R q y)

namespace Readout
variable {A : Set X} {R : Q → X → Y} (H : Readout R l d A)

include H in
theorem pair_limit (x y : X) :
    Tendsto (fun q => pair (R q x) (R q y)) l (𝓝 (d * pair x y)) := by
  have hz (z : X) : Tendsto (fun q => size (R q z)^2) l (𝓝 (d * size z ^ 2)) := by
    simpa only [H.zero,dist_origin] using H.asymptotic z 0
  have hp := (((hz x).add (hz y)).sub (H.asymptotic x y)).div_const 2
  rwa [show d * pair x y = (d * size x^2 + d * size y^2 - d * dist x y^2) / 2 by
    rw [pair_eq];ring]

include H in
theorem short (B x y : X) :
    ∀ᶠ q in l, |pair (R q B) (R q x) - pair (R q B) (R q y) -
      d * (pair B x - pair B y)| ≤ (d/2)*dist x y := by
  by_cases h : x = y
  · subst y
    simp
  have hr := mul_pos (half_pos H.positive) (dist_pos.mpr h)
  have he := (H.pair_limit B x).sub (H.pair_limit B y)
  rw [← mul_sub] at he
  exact (Metric.tendsto_nhds.mp he _ hr).mono (fun q hq => (Real.dist_eq .. ▸ hq.le))

include H in
theorem short_all (hA : A.Finite) (B : X) :
    ∀ᶠ q in l, ∀ x ∈ A, ∀ y ∈ A,
      |pair (R q B) (R q x) - pair (R q B) (R q y) - d * (pair B x - pair B y)| ≤
        (d/2)*dist x y :=
  (eventually_all_finite hA).mpr fun x _ => (eventually_all_finite hA).mpr fun y _ => H.short B x y

theorem transfer_error {a b c d x : ℝ} (hd : 0 < d)
    (h1 : |a - b| ≤ d/2*x) (h2 : |b - d*c| ≤ d/2*x) :
    |a/d - c| ≤ x := by
  rw [div_sub' hd.ne',abs_div,abs_of_pos hd,div_le_iff₀ hd]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

include H in
theorem transfer (q : Q) (B : X) (Z : Y)
    (hn : dist Z (R q B) ≤ √d / 2) {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (hs : |pair (R q B) (R q x) - pair (R q B) (R q y) - d * (pair B x - pair B y)| ≤
        (d/2)*dist x y) :
    |pair Z (R q x) / d - pair Z (R q y) / d - (pair B x - pair B y)| ≤ dist x y := by
  rw [← sub_div]
  apply transfer_error H.positive _ hs
  have he := abs_cross_le Z (R q B) (R q x) (R q y)
  rw [cross_eq] at he
  have hm : dist (R q x) (R q y) = √d * dist x y := by
    rw [← sqrt_sq dist_nonneg, H.exact_dist q x hx y hy,
      sqrt_mul H.positive.le,sqrt_sq dist_nonneg]
  apply le_trans (b := dist Z (R q B) * dist (R q x) (R q y))
  · convert he using 2
    ring
  · rw [hm]
    convert mul_le_mul_of_nonneg_right hn (mul_nonneg (sqrt_nonneg d) (dist_nonneg (x := x) (y := y))) using 1
    rw [show √d / 2 * (√d * dist x y) = (√d)^2/2 * dist x y by ring,sq_sqrt H.positive.le]

theorem simultaneous [l.NeBot] {z : Family X} {N : ℕ} {ε : ℝ} (B : X)
    (H : Readout R l d (tests z.T z.D z.S N))
    (h : ∀ᶠ q in l, ∃ Z : Y, dist Z (R q B) ≤ √d / 2 ∧
      d * (1/200) ≤ pair Z (R q z.S) ∧
      ∀ a < N, |pair Z (R q (z.D a)) - pair Z (R q (z.T (a+1)))| ≤ d * ε) :
    Simultaneous cadd (pair B) z.T z.D z.S N ε := by
  obtain ⟨q,hq,Z,hn,hs,hm⟩ := ((H.short_all (finite_tests ..) B).and h).exists
  refine ⟨fun x => pair Z (R q x) / d, ?_,?_,?_,?_⟩
  · intro x hx y hy
    exact H.transfer q B Z hn hx hy (hq x hx y hy)
  · intro x hx y hy _
    dsimp only
    rw [H.add q x hx y hy,← add_div]
    exact div_le_div_of_nonneg_right (Tame.pair_super _ _ _) H.positive.le
  · rw [le_div_iff₀ H.positive,mul_comm]
    exact hs
  · intro a ha
    rw [← sub_div,abs_div,abs_of_pos H.positive,div_le_iff₀ H.positive,mul_comm]
    exact hm a ha

end Readout
end
end Tame.Comparison
