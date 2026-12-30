module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
End of Section 5. All increments use the same potential.
The Lipschitz bound is used once, between the endpoints.
-/
namespace Tame.Comparison
open Real

variable {X : Type*} [Dist X]

def tests (T D : ℕ → X) (S : X) (N : ℕ) : Set X :=
  {x | x = S ∨ (∃ a ≤ N, x = T a) ∨ (∃ a < N, x = D a)}

/-- Simultaneous comparison on the specified test family. -/
def Simultaneous (add : X → X → X) (B : X → ℝ)
    (T D : ℕ → X) (S : X) (N : ℕ) (ε : ℝ) : Prop :=
  ∃ ψ : X → ℝ,
    (∀ x ∈ tests T D S N, ∀ y ∈ tests T D S N,
      |ψ x - ψ y - (B x - B y)| ≤ dist x y) ∧
    (∀ x ∈ tests T D S N, ∀ y ∈ tests T D S N, add x y ∈ tests T D S N →
      ψ x + ψ y ≤ ψ (add x y)) ∧
    1/200 ≤ ψ S ∧
    ∀ a < N, |ψ (D a) - ψ (T (a+1))| ≤ ε

theorem telescope {N : ℕ} {ε s : ℝ} (u v : ℕ → ℝ)
    (shift : ∀ a < N, v a + s ≤ u a)
    (matchStep : ∀ a < N, |v a - u (a+1)| ≤ ε) :
    u N - u 0 ≤ N * (ε - s) := by
  have aux (m : ℕ) (hm : m ≤ N) : u m - u 0 ≤ m * (ε - s) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      have h := (abs_le.mp (matchStep m hm)).1
      linarith [ih (Nat.le_of_succ_le hm), shift m hm]
  exact aux N le_rfl

theorem upper {add : X → X → X} {B : X → ℝ} {T D : ℕ → X} {S : X}
    {N : ℕ} {ε : ℝ} (hN : 0 < N)
    (shift : ∀ a < N, add (D a) S = T a)
    (hd : dist (T N) (T 0) ≤ √(N : ℝ))
    (sim : Simultaneous add B T D S N ε) :
    (B (T N) - B (T 0)) / N ≤ -1/200 + ε + √(N : ℝ) / N := by
  obtain ⟨ψ, hl, hs, hS, hm⟩ := sim
  have ht {a} (ha : a ≤ N) : T a ∈ tests T D S N :=
    Or.inr (Or.inl ⟨a, ha, rfl⟩)
  have hv (a) (ha : a < N) : ψ (D a) + ψ S ≤ ψ (T a) := by
    have h := hs (D a) (Or.inr (Or.inr ⟨a,ha,rfl⟩)) S (Or.inl rfl)
      (by rw [shift a ha]; exact ht ha.le)
    rwa [shift a ha] at h
  have he := telescope (N := N) (ε := ε) (ψ ∘ T) (ψ ∘ D) hv hm
  simp only [Function.comp_apply] at he
  have ho := (abs_le.mp ((hl _ (ht le_rfl) _ (ht (Nat.zero_le N))).trans hd)).1
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith [mul_le_mul_of_nonneg_left hS hp.le]

theorem upper_million {add : X → X → X} {B : X → ℝ} {T D : ℕ → X} {S : X}
    (shift : ∀ a < 1000000, add (D a) S = T a)
    (hd : dist (T 1000000) (T 0) ≤ √(1000000 : ℝ))
    (sim : Simultaneous add B T D S 1000000 (1/1000)) :
    (B (T 1000000) - B (T 0)) / 1000000 ≤ -3/1000 := by
  have h := upper (N := 1000000) (by decide) shift (by norm_num; exact hd) sim
  have he : √(1000000 : ℝ) = 1000 :=
    (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0 : ℝ) < 1000)).mpr (by norm_num)
  norm_num [he] at h ⊢
  exact h

theorem combine {α θ r : ℝ}
    (small : r ≤ 1/1000)
    (close : ∀ δ : ℝ, 0 < δ → ∃ z : ℝ, -α * θ - r ≤ z + δ ∧ z ≤ -3/1000) :
    2/1000 ≤ α * θ := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨z, hz, hu⟩ := close δ hδ
  linarith

theorem column_log {A n : ℕ} {c l : ℝ} (hn : 1 < n)
    (hθ : 2/1000 ≤ c * l * (log A / log n)) :
    log n ≤ 500 * c * l * log A := by
  have hlog : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  rw [← mul_div_assoc, le_div_iff₀ hlog] at hθ
  linarith

theorem cocycle_log {z A n : ℕ} (hz : 0 < z) (ha : 1 ≤ A) (hf : z ≤ A * n)
    {c l : ℝ} (hl : 1 ≤ l)
    (large : A < n → log n ≤ 500 * c * l * log A) :
    log z ≤ max 2 (1 + 500*c) * l * log A := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hf; omega
  have hza : 0 < (A : ℝ) := by exact_mod_cast ha
  have hzn : 0 < (n : ℝ) := by exact_mod_cast hn
  have hla : 0 ≤ log A := log_nonneg (by exact_mod_cast ha)
  have h := log_le_log (show 0 < (z : ℝ) by exact_mod_cast hz)
    (show (z : ℝ) ≤ A * (n : ℝ) by exact_mod_cast hf)
  rw [log_mul hza.ne' hzn.ne'] at h
  have hd := mul_le_mul_of_nonneg_right hl hla
  have hnl : 0 ≤ l := by linarith
  rcases le_or_gt n A with hs | hg
  · refine le_trans (b := 2 * l * log A) ?_
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hnl) hla)
    have h' := log_le_log hzn (show (n : ℝ) ≤ A by exact_mod_cast hs)
    linarith
  · refine le_trans (b := (1 + 500*c) * l * log A) ?_
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hnl) hla)
    linarith [large hg]

end Tame.Comparison
