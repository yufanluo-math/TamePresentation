module
public import Tame.SimpleProduct

@[expose] public section

/-! Strict comparison of the number available with the two exceptional families. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

theorem exponent_gap {t n : ℕ} (h : 16 ≤ m) (ht : 1 ≤ t)
    (hn : m * t < n + t) :
    3*t + m*(t/2) ≤ (m-5)*t ∧ (m-5)*t + 1 < n-2 := by
  have e := Nat.mul_le_mul_right t h
  have hd := Nat.mul_le_mul_left m (show t/2*2 ≤ t by omega)
  rw [← Nat.mul_assoc] at hd
  rw [Nat.sub_mul]
  omega

lemma strict_gap {s t n : ℕ} (hs : 1 < s) (h : 16 ≤ m) (ht : 1 ≤ t)
    (hn : m * t < n + t) :
    (s^t)^(m-5) + s^(3*t + m*(t/2)) < s^(n-2) := by
  obtain ⟨a,b⟩ := exponent_gap h ht hn
  rw [← pow_mul,mul_comm t (m-5)]
  have p : 0 < s := by omega
  calc
    _ ≤ s^((m-5)*t) + s^((m-5)*t) := Nat.add_le_add_left (Nat.pow_le_pow_right p a) _
    _ ≤ s^((m-5)*t + 1) := by rw [pow_succ,← mul_two]; exact Nat.mul_le_mul_left _ hs
    _ < _ := Nat.pow_lt_pow_right hs b

end Tame.Lifting

