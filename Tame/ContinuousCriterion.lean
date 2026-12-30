module
public import Tame.ContinuousBound
public import Tame.RankSimple

@[expose] public section

/-! A continuous version of the finite-group criterion.
All quantifiers range over genuine continuous cocycles, without
passing to cohomology classes. -/
namespace Tame
open Function Set Real
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A : Type v} [Group A] {d : ℕ}

def ContinuousEstimate (G : Type u) [Group G] [TopologicalSpace G] (c : ℝ) : Prop :=
  ∀ (A : Type v) [Group A] [Finite A] (ρ : G →* MulAut A), IsLocallyConstant ρ →
    Finite (ContinuousZ1 ρ) ∧ log (Nat.card (ContinuousZ1 ρ)) ≤ c * log (Nat.card A)

theorem GeneratedBy.restrict (h : GeneratedBy G d) (ρ : G →* MulAut A) :
    Nonempty (ContinuousZ1 ρ ↪ (Fin d → A)) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨⟨fun v => v.val.val ∘ t,?_⟩⟩
  intro a b e
  have hc : IsClosed ((Z1.agree a.val b.val : Subgroup G) : Set G) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [a.property.eventually_eq x, b.property.eventually_eq x] with y ha hb
    change a.val.val y ≠ b.val.val y
    rw [ha,hb]
    exact hx
  have hs : Subgroup.closure (range t) ≤ Z1.agree a.val b.val := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact congrFun e i
  have hl := (Subgroup.closure (range t)).topologicalClosure_minimal hs hc
  rw [ht] at hl
  exact Subtype.ext (Subtype.ext (funext fun x => hl (show x ∈ (⊤ : Subgroup G) from trivial)))

theorem GeneratedBy.continuous_estimate (h : GeneratedBy G d) :
    ContinuousEstimate.{u,v} G d := by
  intro B _ _ ρ _
  obtain ⟨e⟩ := h.restrict ρ
  have hf := Finite.of_injective _ e.injective
  have : Nonempty (ContinuousZ1 ρ) :=
    ⟨⟨⟨fun _ => 1,fun _ _ => by simp⟩, (IsLocallyConstant.iff_eventually_eq _).mpr
      (fun _ => Filter.Eventually.of_forall fun _ => rfl)⟩⟩
  refine ⟨hf,?_⟩
  have hl := log_le_log (Nat.cast_pos.mpr (Nat.card_pos (α := ContinuousZ1 ρ)))
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ e.injective))
  rwa [Nat.card_fun,Nat.card_fin,Nat.cast_pow,log_pow] at hl

omit [IsTopologicalGroup G] in
theorem ContinuousEstimate.on_quotient {c : ℝ} (h : ContinuousEstimate.{u,v} G c)
    {J : Type v} [Group J] [Finite J] [TopologicalSpace J] [DiscreteTopology J]
    (f : G →* J) (hc : Continuous f) (hs : Surjective f) :
    Lifting.LogBound J c := by
  intro B _ _ σ
  have hl : IsLocallyConstant (σ.comp f) := fun t => (isOpen_discrete (σ ⁻¹' t)).preimage hc
  obtain ⟨hf,hb⟩ := h B (σ.comp f) hl
  let e : Z1 σ ↪ ContinuousZ1 (σ.comp f) :=
    ⟨fun v => ⟨Z1.inflate f v,fun t => (isOpen_discrete (v.val ⁻¹' t)).preimage hc⟩,
      fun _ _ hv => Z1.inflate_injective hs (congrArg Subtype.val hv)⟩
  exact (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ e.injective))).trans hb

end Tame
