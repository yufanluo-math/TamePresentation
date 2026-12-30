module
public import Tame.Descent
public import Tame.RootBound

@[expose] public section

/-! Passage from E/K to its absolute normal closure. The normal closure of
K is formed inside the finite top field and compared with a fixed model by
uniqueness of normal closures. -/
open NumberField IntermediateField

namespace Tame

section
variable {K E L : Type*} [Field K] [Field E] [Field L]
    [NumberField K] [NumberField E] [NumberField L] [Algebra K E] [IsGalois K E]

theorem normalClosure_tame [IsGalois ℚ L] [hn : IsNormalClosure ℚ E L]
    {N : ℕ} (ht : TameOver K E N) :
    TameOver (normalClosure ℚ K L) L N := by
  apply tameOver_of_kill
  intro P σ test
  let τ : Gal(L/ℚ) := σ.restrictScalars ℚ
  have htop : normalClosure ℚ E L = ⊤ :=
    (Algebra.IsAlgebraic.isNormalClosure_iff.mp hn).2
  have hfix : (⊤ : IntermediateField ℚ L) ≤ fixedBy τ := by
    rw [← htop,normalClosure_le_iff]
    intro φ x hx
    obtain ⟨y, rfl⟩ := hx
    apply fix_embedding ht φ.toRingHom test _ y
    intro a
    let f := φ.comp (IsScalarTower.toAlgHom ℚ K E)
    have ha : f a ∈ normalClosure ℚ K L := f.fieldRange_le_normalClosure ⟨a,rfl⟩
    exact σ.commutes (⟨f a,ha⟩ : normalClosure ℚ K L)
  apply AlgEquiv.ext
  intro x
  exact hfix (show x ∈ (⊤ : IntermediateField ℚ L) from trivial)

end

/-- A fixed model of the absolute normal closure, independent of the finite layer. -/
noncomputable abbrev absoluteClosure (K : Type*) [Field K] [NumberField K] :=
  normalClosure ℚ K (AlgebraicClosure K)

instance absoluteClosure_numberField (K : Type*) [Field K] [NumberField K] :
    NumberField (absoluteClosure K) :=
  NumberField.of_module_finite ℚ _

theorem absoluteClosure_normal (K : Type*) [Field K] [NumberField K] :
    IsNormalClosure ℚ K (absoluteClosure K) := by
  have : Nonempty (K →ₐ[ℚ] AlgebraicClosure K) :=
    ⟨IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)⟩
  have halg : IsAlgClosure ℚ (AlgebraicClosure K) :=
    ⟨AlgebraicClosure.isAlgClosed K, Algebra.IsAlgebraic.trans ℚ K _⟩
  have hn : Normal ℚ (AlgebraicClosure K) := IsAlgClosure.normal ℚ _
  exact isNormalClosure_normalClosure ℚ K (AlgebraicClosure K)

instance absoluteClosure_galois (K : Type*) [Field K] [NumberField K] :
    IsGalois ℚ (absoluteClosure K) := by
  have := absoluteClosure_normal K
  have hn : Normal ℚ (absoluteClosure K) := IsNormalClosure.normal (K := K)
  exact ⟨⟩

theorem rootLog_congr {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    (f : K ≃ₐ[ℚ] L) : rootLog K = rootLog L := by
  rw [rootLog, rootLog, discr_eq_discr_of_algEquiv K f, f.toLinearEquiv.finrank_eq]

theorem closure_bound {K E L : Type*} [Field K] [Field E] [Field L]
    [NumberField K] [NumberField E] [NumberField L] [Algebra K E] [IsGalois K E]
    [IsGalois ℚ L] [IsNormalClosure ℚ E L] (e : E →ₐ[ℚ] L)
    {N : ℕ} (hp : 0 < N) (ht : TameOver K E N) :
    rootLog L ≤ rootLog (absoluteClosure K) + Real.log N := by
  have : Nonempty (K →ₐ[ℚ] L) := ⟨e.comp (IsScalarTower.toAlgHom ℚ K E)⟩
  have := absoluteClosure_normal K
  let f : normalClosure ℚ K L ≃ₐ[ℚ] absoluteClosure K := IsNormalClosure.equiv (K := K)
  rw [← rootLog_congr f]
  exact rootLog_le_of_tame _ L hp (normalClosure_tame ht)

theorem absoluteClosure_bound {K E : Type*} [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois K E] {N : ℕ} (hp : 0 < N) (ht : TameOver K E N) :
    rootLog (absoluteClosure E) ≤ rootLog (absoluteClosure K) + Real.log N := by
  have := absoluteClosure_normal E
  exact closure_bound (IsScalarTower.toAlgHom ℚ E (absoluteClosure E)) hp ht

end Tame
