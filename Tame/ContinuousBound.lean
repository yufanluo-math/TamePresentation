module
public import Tame.ContinuousCocycles

@[expose] public section

/-! Uniform control of all continuous, twisted cocycles on the full
infinite extension via finite subfamilies. -/
namespace Tame
open Real Lifting Function
universe u v w

lemma copy_coefficient (A : Type v) [Group A] [Finite A] :
    ∃ (B : Type u) (_ : Group B) (_ : Finite B), Nonempty (A ≃* B) := by
  have lift (B : Type u) (i : B ≃ A) : ∃ _ : Group B, Nonempty (A ≃* B) := by
    let _ := i.group
    exact ⟨inferInstance, ⟨i.mulEquiv.symm⟩⟩
  let B := ULift.{u} (Fin (Nat.card A))
  obtain ⟨g,j⟩ := lift B (Equiv.ulift.trans (Finite.equivFin A).symm)
  exact ⟨B,g,inferInstance,j⟩

lemma Lifting.LogBound.any_coeff {G : Type u} [Group G] [Finite G] {c : ℝ}
    (h : LogBound G c) {A : Type v} [Group A] [Finite A] (ρ : G →* MulAut A) :
    log (Nat.card (Z1 ρ)) ≤ c * log (Nat.card A) := by
  obtain ⟨B,_,_,⟨e⟩⟩ := copy_coefficient.{u,v} A
  let f := MulEquiv.refl G
  have t := Z1.transport f e ρ
  refine (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ t.injective))).trans ?_
  have b := h _ (Z1.transportAction f e ρ)
  rw [← Nat.card_congr e.toEquiv] at b
  exact b

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  {A : Type v} [Group A] [Finite A] {ρ : Gal(L/K) →* MulAut A}

theorem continuous_bound {c : ℝ}
    (h : ∀ F : FiniteGaloisIntermediateField K L, LogBound Gal(F/K) c)
    (hρ : IsLocallyConstant ρ) :
    Finite (ContinuousZ1 ρ) ∧ log (Nat.card (ContinuousZ1 ρ)) ≤ c * log (Nat.card A) := by
  have card (ι : Type (max u v)) [Finite ι] (v : ι ↪ ContinuousZ1 ρ) :
      (Nat.card ι : ℝ) ≤ exp (c * log (Nat.card A)) := by
    obtain ⟨F,σ,⟨e⟩⟩ := galois_descend hρ v
    refine (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ e.injective)).trans ?_
    exact (log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)).mp ((h F).any_coeff σ)
  have hf : Finite (ContinuousZ1 ρ) := by
    apply Finite.of_not_infinite
    intro hi
    obtain ⟨n,hn⟩ := exists_nat_gt (exp (c * log (Nat.card A)))
    let e : ULift.{max u v} (Fin n) ↪ ℕ :=
      Equiv.ulift.toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
    have ht := card _ (e.trans (Infinite.natEmbedding _))
    rw [Nat.card_congr Equiv.ulift, Nat.card_fin] at ht
    exact hn.not_ge ht
  have : Nonempty (ContinuousZ1 ρ) :=
    ⟨⟨⟨fun _ => 1,fun g f => by simp⟩,(IsLocallyConstant.iff_eventually_eq _).mpr (fun _ => Filter.Eventually.of_forall fun _ => rfl)⟩⟩
  exact ⟨hf,(log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)).mpr
    (card _ (Embedding.refl _))⟩

theorem tame_continuous_bound (K : Type u) [Field K] [NumberField K] (S : Finset (PrimePlace K))
    {C : ℝ} (hc : 0 ≤ C) (h : CocycleEstimate.{u,u} C) (ρ : Gtame K S →* MulAut A)
    (hρ : IsLocallyConstant ρ) :
    Finite (ContinuousZ1 ρ) ∧
      log (Nat.card (ContinuousZ1 ρ)) ≤ relativeCap K S C * log (Nat.card A) := by
  apply continuous_bound _ hρ
  intro F
  have : NumberField F := NumberField.of_module_finite K F
  exact relative_cocycles K S hc h F (admissible_of_embedding K S F.toIntermediateField.val)

end Tame
