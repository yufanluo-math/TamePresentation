module
public import Tame.LiftCount

@[expose] public section

/-! Descent to a chief factor and a direct rank bound in the soluble case. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

variable {k : ℕ}

def Abundant (G : Type u) [Group G] (k : ℕ) : Prop :=
  ∃ (A : Type u) (_ : Group A) (_ : Finite A) (_ : Nontrivial A) (ρ : G →* MulAut A),
    Nat.card A ^ k ≤ Nat.card (Z1 ρ)

theorem Abundant.pull [Finite G] {J : Type u} [Group J] (h : Abundant J k)
    (f : G →* J) (hf : Surjective f) : Abundant G k := by
  obtain ⟨A,_,_,_,ρ,h⟩ := h
  exact ⟨A,inferInstance,inferInstance,inferInstance,ρ.comp f,
    h.trans (Z1.card_le_inflate ρ f hf)⟩

theorem quotient_lt [Finite G] (N : Subgroup G) (hne : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  have := N.nontrivial_iff_ne_bot.mpr hne
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N]
  exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card

theorem critical {G : Type u} [Group G] [Finite G] (h : m < Group.rank G) :
    ∃ (J : Type u) (_ : Group J) (_ : Finite J) (f : G →* J), Surjective f ∧
    m < Group.rank J ∧ ∀ N : Subgroup J, ∀ (_ : N.Normal), N ≠ ⊥ → Group.rank (J ⧸ N) ≤ m := by
  classical
  by_cases hc : ∀ N : Subgroup G, ∀ (_ : N.Normal), N ≠ ⊥ → Group.rank (G ⧸ N) ≤ m
  · exact ⟨G, inferInstance,inferInstance,MonoidHom.id G, surjective_id,h,hc⟩
  push Not at hc
  obtain ⟨N,_,hne,hq⟩ := hc
  have smaller := quotient_lt N hne
  obtain ⟨J,_,_,f,hf,hj,e⟩ := critical (G := G ⧸ N) hq
  exact ⟨J,inferInstance,inferInstance, f.comp (QuotientGroup.mk' N),
    hf.comp (QuotientGroup.mk'_surjective N),hj,e⟩
termination_by Nat.card G
decreasing_by exact smaller

/-- In a quotient minimal for failure of generation, an abelian
minimal normal subgroup alone gives the full exponent. -/
theorem abelian_step [Finite G] (h : m < Group.rank G)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hc : IsChief N)
    (hq : Group.rank (G ⧸ N) ≤ m) : Abundant G m := by
  have := N.nontrivial_iff_ne_bot.mpr hc.1
  exact ⟨N,inferInstance,inferInstance,inferInstance,MulAut.conjNormal,
    abelian_count N h hc hq⟩

theorem abundant_solvable [Finite G] [Group.IsSolvable G] (h : m < Group.rank G) :
    Abundant G m := by
  obtain ⟨J,_,_,f,hf,hj,c⟩ := critical h
  have := Group.isSolvable_of_surjective hf
  have : Nontrivial J := not_subsingleton_iff_nontrivial.mp (fun hs =>
    hj.not_ge (Group.rank_eq_zero_iff.mpr hs |>.trans_le (Nat.zero_le m)))
  obtain ⟨N,hn,hc⟩ := chief_exists (G := J)
  have := chief_abelian N hc
  exact (abelian_step hj N hc (c N hn hc.1)).pull f hf

def LogBound (G : Type u) [Group G] (c : ℝ) : Prop :=
  ∀ (A : Type u) [Group A] [Finite A] (ρ : G →* MulAut A),
    Real.log (Nat.card (Z1 ρ)) ≤ c * Real.log (Nat.card A)

theorem Abundant.le {c : ℝ} (a : Abundant G k) (h : LogBound G c) : (k:ℝ) ≤ c := by
  obtain ⟨A,_,_,_,ρ,hk⟩ := a
  have ha : 1 < (Nat.card A : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := A))
  have hn := zero_lt_one.trans ha
  have e := (Real.log_le_log (pow_pos hn k) (show (Nat.card A : ℝ) ^ k ≤ Nat.card (Z1 ρ) by exact_mod_cast hk)).trans (h A ρ)
  rw [Real.log_pow] at e
  exact le_of_mul_le_mul_right e (Real.log_pos ha)

theorem rank_solvable [Finite G] [Group.IsSolvable G] {c : ℝ} (hc : 0 ≤ c)
    (h : LogBound G c) : (Group.rank G : ℝ) ≤ 1 + c := by
  by_cases h₀ : Group.rank G = 0
  · rw [h₀,Nat.cast_zero]; exact add_nonneg zero_le_one hc
  have e := abundant_solvable (G := G) (m := Group.rank G - 1) (by omega)
  have k := e.le h
  rw [Nat.cast_sub (by omega), Nat.cast_one] at k
  linarith

end Tame.Lifting
