module
public import Tame.TransportPrice

@[expose] public section

/-! Elementary identities for lifting and for the two overlapping
gradings. All the defects are measured on the ordinary map. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
namespace Tame.Aux
open Terminal
noncomputable section
variable {U V : Type*} [RankLat U] [RankLat V] {m : ℝ} {f : U → V}

theorem gap_add_loss (hf : Grade m f) (A B : U) :
    gap (f A) (f B) + loss f A B = m * (len A - len (A ⊓ B)) := by
  rw [gap_eq_sup,loss,hf.len_eq,hf.len_eq]
  linarith only [congrArg (m * ·) (len_val A B)]

theorem long_gap (hf : Grade m f) (A B : U) :
    gap (f (A ⊔ B)) (f A ⊔ f B) = loss f A B :=
  gap_of_ge (sup_le (hf.mono le_sup_left) (hf.mono le_sup_right))

theorem nested_gap (V₀ : U) {X Y : U} (h : Y ≤ X) :
    gap (V₀ ⊓ X) Y = len (V₀ ⊓ X) - len (V₀ ⊓ Y) := by
  rw [gap,inf_assoc,inf_eq_right.mpr h]

theorem block_gap (A B C : U) :
    len A - len (A ⊓ (B ⊔ C)) = gap (C ⊔ A) (C ⊔ B) := by
  rw [sup_comm B C,← show gap A (C ⊔ B) = len A - len (A ⊓ (C ⊔ B)) from rfl]
  rw [gap_eq_sup,gap_eq_sup]
  congr 1
  simp only [sup_comm,sup_left_comm,sup_idem]

theorem decreases (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → f i ≤ f (i+1)) : f a ≤ f b := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (ih fun i h₁ h₂ => h i h₁ (by omega)).trans (h n hn (by omega))

theorem accumulate (f z : ℕ → ℝ) {n : ℕ}
    (h : ∀ i, i < n → f i - f (i+1) ≤ z i) :
    f 0 - f n ≤ ∑ i ∈ Finset.range n, z i := by
  rw [← Finset.sum_range_sub' f n]
  exact Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)

end
end Tame.Aux
