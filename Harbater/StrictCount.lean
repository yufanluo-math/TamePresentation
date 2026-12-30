module
public import Harbater.DiagonalEstimate

@[expose] public noncomputable section
namespace Tame.Lifting
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

lemma card_five [Finite G] (h : ¬ IsMulCommutative G) : 5 ≤ Nat.card G := by
  let := Fintype.ofFinite G
  rw [isMulCommutative_iff] at h
  obtain ⟨a,ha⟩ := not_forall.mp h
  obtain ⟨b,hb⟩ := not_forall.mp ha
  have ab : a * b ≠ b * a := hb
  have na : a ≠ 1 := fun he => ab (by rw [he,one_mul,mul_one])
  have nb : b ≠ 1 := fun he => ab (by rw [he,one_mul,mul_one])
  have ne : a ≠ b := fun he => ab (by rw [he])
  have n1 : a * b ≠ 1 := fun he => ab (he.trans (mul_eq_one_comm.mp he).symm)
  have n2 : b * a ≠ 1 := fun he => n1 (mul_eq_one_comm.mp he)
  rw [Nat.card_eq_fintype_card]
  refine le_trans ?_ (Finset.card_le_univ ({a*b,b*a,a,b,1} : Finset G))
  rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem,Finset.card_singleton] <;> simp [na,nb,ne,n1,n2,ab]

lemma subsets_cost {s t : ℕ} (hs : 5 ≤ s) (ht : 2 ≤ t) : 2^t+1 ≤ s^(t-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, t = k+2 := ⟨t-2,by omega⟩
  rw [show k+2-1 = k+1 by omega]
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    rw [show k.succ+2 = (k+2)+1 by omega,pow_succ,pow_succ s k.succ]
    exact le_trans (by omega : 2^(k+2)*2+1 ≤ s^(k+1)*5)
      (Nat.mul_le_mul_left _ hs)

lemma strict_count {s t : ℕ} (hs : 5 ≤ s) (ht : 2 ≤ t) (hm : 4 ≤ m) :
    (s^t)^(m-2) + 2^t*s^((m-1)*t) < s^(m*t-1) := by
  have hs' : 1 < s := by omega
  have hl : (m-2)*t < (m-1)*t := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have sum : (m-1)*t + (t-1) = m*t-1 := by
    have h := Nat.mul_le_mul_right t hm
    rw [Nat.sub_mul]
    omega
  rw [← pow_mul,mul_comm t (m-2),← sum,pow_add,mul_comm (s^((m-1)*t))]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ (subsets_cost hs ht))
  rw [add_mul,one_mul,add_comm (2^t * _)]
  exact Nat.add_lt_add_right (Nat.pow_lt_pow_right hs' hl) _

#print axioms strict_count

end Tame.Lifting
