module
public import Tame.Rows
public import Tame.AuxiliaryPrime
public import Tame.AdjoinI
public import Tame.Comparison

@[expose] public section

/-! Elimination of the assumptions on i and the auxiliary prime in Proposition 1. -/

open NumberField Real
open scoped NumberField

namespace Tame
universe u v

noncomputable def heightP (L : Type*) [Field L] [NumberField L] (p : ℕ) : ℝ :=
  1 + log p + rootLog L

theorem heightP_one_le (L : Type*) [Field L] [NumberField L] {p : ℕ} (hp : 0 < p) :
    1 ≤ heightP L p := by
  unfold heightP
  linarith [rootLog_nonneg L, log_nonneg (show 1 ≤ (p : ℝ) by exact_mod_cast hp)]

def AuxiliaryEstimate (C : ℝ) : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L],
    (∃ i : L, i ^ 2 = -1) → ∀ p : ℕ, p.Prime → 2 < p →
      Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p : ℤ)}) →
      ∀ (A : Type v) [Group A] [Finite A] (ρ : Gal(L/ℚ) →* MulAut A),
        log (Nat.card (Z1 ρ)) ≤ C * heightP L p * log (Nat.card A)

def CocycleEstimate (C : ℝ) : Prop :=
  ∀ (L : Type u) [Field L] [NumberField L] [IsGalois ℚ L],
    ∀ (A : Type v) [Group A] [Finite A] (ρ : Gal(L/ℚ) →* MulAut A),
      log (Nat.card (Z1 ρ)) ≤ C * (1 + rootLog L) * log (Nat.card A)

theorem cocycle_of_auxiliary {C : ℝ} (hC : 0 ≤ C) (h : AuxiliaryEstimate.{u,v} C) :
    CocycleEstimate.{u,v} (6 * C) := by
  intro L _ _ _ A _ _ ρ
  obtain ⟨F, _, _, _, _, hi, hf⟩ := extension_with_i L
  obtain ⟨p, hp, ho, hu, he⟩ := auxiliary_prime F
  let f : Gal(F/ℚ) →* Gal(L/ℚ) := AlgEquiv.restrictNormalHom L
  have hsur : Function.Surjective f :=
    AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L) F
  have hlog : 0 ≤ log (Nat.card A) := log_nonneg (by exact_mod_cast Nat.card_pos (α := A))
  have hh : heightP F p ≤ 6 * (1 + rootLog L) := by
    unfold heightP
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num),
      log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num), rootLog_nonneg L]
  calc
    _ ≤ log (Nat.card (Z1 (ρ.comp f))) :=
      log_le_log (Nat.cast_pos.mpr Nat.card_pos)
        (Nat.cast_le.mpr (Z1.card_le_inflate ρ f hsur))
    _ ≤ _ := h F hi p hp ho hu A (ρ.comp f)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hh hC).trans_eq (by ring)) hlog

end Tame
