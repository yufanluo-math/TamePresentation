module
public import Tame.FiberSwap
public import Tame.Comparison
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-! Make both the number of labels and the common fibre size powers of two,
with an arbitrarily small exceptional set. -/
namespace Tame.Dyadic

noncomputable section
variable {G : Type*} {d : Shape}

def regularEquiv :
    {x : Space G d // regular x} ≃ (Fin d.a × G) × (G × Clock G × Fin d.b) where
  toFun x := by
    rcases x with ⟨⟨p | i, q | j⟩, h⟩
    · exact (p,q)
    all_goals exact False.elim h
  invFun x := ⟨(.inl x.1, .inl x.2), trivial⟩
  left_inv := by
    rintro ⟨⟨p | i, q | j⟩, h⟩
    · rfl
    all_goals exact False.elim h
  right_inv _ := rfl

variable (G) [Finite G] [Nonempty G] (d)

omit [Nonempty G] in
theorem label_card : Nat.card (Label G d) = d.a * Nat.card G + d.r := by
  rw [Label, Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_fin]

theorem index_card : Nat.card (Index G d) = Nat.card G ^ 2 * d.b + d.s := by
  rw [Index, Nat.card_sum, Nat.card_prod, Nat.card_prod, Clock, Nat.card_zmod,
    Nat.card_fin, Nat.card_fin, pow_two, mul_assoc]

omit [Finite G] [Nonempty G] in
theorem regular_card : Nat.card {x : Space G d // regular x} =
    d.a * Nat.card G * (Nat.card G ^ 2 * d.b) := by
  rw [Nat.card_congr regularEquiv, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Clock, Nat.card_zmod, Nat.card_fin, Nat.card_fin, pow_two, mul_assoc (Nat.card G)]

def shape (n k : ℕ) : Shape :=
  ⟨2^k / n, 2^k / n^2, 2^k % n, 2^k % n^2⟩

theorem shape_label (n k : ℕ) : (shape n k).a * n + (shape n k).r = 2^k := by
  unfold shape
  dsimp
  rw [mul_comm, Nat.div_add_mod]

theorem shape_index (n k : ℕ) : n^2 * (shape n k).b + (shape n k).s = 2^k :=
  Nat.div_add_mod _ _

def Adequate (G : Type*) (d : Shape) (k : ℕ) (ξ : ℝ) : Prop :=
  Nat.card (Label G d) = 2^k ∧ Nat.card (Index G d) = 2^k ∧
    (1 - ξ) * Nat.card (Space G d) ≤ (Nat.card {x : Space G d // regular x} : ℝ)

theorem round_bound {X u v r s : ℕ} {ξ : ℝ} (hu : u+r = X) (hv : v+s = X)
    (h : (r : ℝ) + s ≤ ξ * X) :
    (1 - ξ) * (X : ℝ) * X ≤ (u : ℝ) * v := by
  have hu' : (u : ℝ) + r = X := by exact_mod_cast hu
  have hv' : (v : ℝ) + s = X := by exact_mod_cast hv
  rw [eq_sub_of_add_eq hu', eq_sub_of_add_eq hv']
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg X),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg s)]

theorem adequate_exists {ξ : ℝ} (hξ : 0 < ξ) : ∃ (d : Shape) (k : ℕ), Adequate G d k ξ := by
  let n := Nat.card G
  have hn : 0 < n := Nat.card_pos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (((n + n^2 : ℕ) : ℝ) / ξ)
    (show (1 : ℝ) < 2 by norm_num)
  let e := shape n k
  have hb : Nat.card (Label G e) = 2^k := (label_card G e).trans (shape_label n k)
  have hi : Nat.card (Index G e) = 2^k := (index_card G e).trans (shape_index n k)
  refine ⟨e, k, hb, hi, ?_⟩
  change (1 - ξ) * (Nat.card (Label G e × Index G e) : ℝ) ≤
    (Nat.card {x : Space G e // regular x} : ℝ)
  rw [Nat.card_prod, hb, hi, regular_card, Nat.cast_mul, ← mul_assoc,
    Nat.cast_mul (e.a * Nat.card G)]
  apply round_bound (shape_label n k) (shape_index n k)
  have hr : e.r + e.s ≤ n + n^2 :=
    Nat.add_le_add (Nat.mod_lt _ hn).le (Nat.mod_lt _ (pow_pos hn _)).le
  have he := (div_lt_iff₀ hξ).mp hk
  rw [mul_comm ξ, ← Nat.cast_add]
  exact (Nat.cast_le.mpr hr).trans (by simpa using he.le)

end
end Tame.Dyadic
