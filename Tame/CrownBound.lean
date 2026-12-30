module
public import Tame.AbelianCrown
public import Tame.Comparison

@[expose] public section

/-!
Numerical form of the crown argument. The literature input is kept as
a proposition to expose its full content in the theorem signature.
-/

namespace Tame

open Function Real

universe u v
variable {G : Type u} [Group G] [Finite G]

/-- The portion of Pagano--Shusterman, Theorem 3.5, used in Section 1.
In the abelian case the splitting identifies the complement with B/A,
so that our scalars are exactly the equivariant endomorphisms. -/
def HasCrown (G : Type u) [Group G] (m : ℕ) : Prop :=
  ∃ (B : Type v) (_ : Group B) (_ : Finite B) (A : Subgroup B) (_ : A.Normal)
    (_ : Nontrivial A) (r : ℕ) (f : G →* crown A r),
    Surjective f ∧ (Nat.card A ^ (m - 2) < r ∨
    ∃ (_ : IsMulCommutative A) (σ : B ⧸ A →* B) (_ : crown.Splits σ) (b : ℕ),
      Nat.card A = Nat.card (crown.scalars σ) ^ b ∧ b * (m - 2) < r)

def PaganoShusterman : Prop :=
  ∀ (J : Type u) [Group J] [Finite J] (m : ℕ), 2 ≤ m → m < Group.rank J →
    HasCrown.{u,v} J m

theorem crown_cocycles {m : ℕ} (h : HasCrown.{u,v} G m) :
    ∃ (A : Type v) (_ : Group A) (_ : Finite A) (_ : Nontrivial A) (ρ : G →* MulAut A),
        Nat.card A ^ (m - 2) ≤ Nat.card (Z1 ρ) := by
  obtain ⟨B, _, _, A, _, _, r, f, hf, h⟩ := h
  rcases h with h | ⟨_, σ, hs, b, he, hb⟩
  · let j : Fin r := ⟨0, by omega⟩
    let τ := crown.action (crown.coord (A := A) j)
    exact ⟨A, inferInstance, inferInstance, inferInstance, τ.comp f,
      h.le.trans ((crown.many_columns j).trans (Z1.card_le_inflate τ f hf))⟩
  · let j : Fin r := ⟨0, by omega⟩
    let τ := crown.action (crown.anchor σ j)
    refine ⟨A, inferInstance, inferInstance, inferInstance, τ.comp f, ?_⟩
    rw [he, ← pow_mul]
    exact (Nat.pow_le_pow_right Nat.card_pos hb.le).trans
      ((crown.many_linearColumns hs j).trans (Z1.card_le_inflate τ f hf))

theorem rank_of_cocycles {c : ℝ} (hc : 0 ≤ c)
    (ps : ∀ m, 2 ≤ m → m < Group.rank G → HasCrown.{u,v} G m)
    (h : ∀ (A : Type v) [Group A] [Finite A] (ρ : G →* MulAut A),
      log (Nat.card (Z1 ρ)) ≤ c * log (Nat.card A)) :
    (Group.rank G : ℝ) ≤ 3 + c := by
  by_cases hsmall : Group.rank G ≤ 3
  · exact le_add_of_le_of_nonneg (by exact_mod_cast hsmall) hc
  let m := Group.rank G - 1
  obtain ⟨A, _, _, _, ρ, he⟩ := crown_cocycles (ps m (by unfold m; omega) (by unfold m; omega))
  have hA : 1 < Nat.card A := by
    let := Fintype.ofFinite A
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hn : 0 < (Nat.card A : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hh := (log_le_log (pow_pos hn (m - 2))
    (show (Nat.card A : ℝ) ^ (m - 2) ≤ Nat.card (Z1 ρ) by exact_mod_cast he)).trans (h A ρ)
  rw [log_pow] at hh
  have hle := le_of_mul_le_mul_right hh (log_pos (by exact_mod_cast hA))
  have heq : Group.rank G = 3 + (m - 2) := by unfold m; omega
  calc
    _ = 3 + ((m - 2 : ℕ) : ℝ) := by exact_mod_cast heq
    _ ≤ _ := add_le_add_right hle _

end Tame
