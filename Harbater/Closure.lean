module
public import Harbater.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.LevelTopology

@[expose] public noncomputable section
namespace Harbater
open Tame Real NumberField
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open IntermediateField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  {F E : Level} {N : ℕ}

def normalLayer (K : Type*) [Field K] [NumberField K] : FiniteLayer ℚ where
  toIntermediateField := normalClosure ℚ K Qbar
  finiteDimensional := inferInstanceAs (FiniteDimensional ℚ (normalClosure ℚ K Qbar))
  isGalois := inferInstanceAs (IsGalois ℚ (normalClosure ℚ K Qbar))

def Contains (F : Level) (K : Type*) [Field K] [NumberField K] :=
  normalClosure ℚ K Qbar ≤ F.field.toIntermediateField

theorem ground_exists (K : Type*) [Field K] [NumberField K] : ∃ F : Level, Contains F K := by
  let I : Level := Classical.ofNonempty
  obtain ⟨F,e⟩ := I.exists_sup_field (normalLayer K)
  refine ⟨F,?_⟩
  unfold Contains
  rw [e]
  exact le_sup_right

def Join (F E : Level) (L : Type*) [Field L] [NumberField L] :=
  E.field.toIntermediateField = F.field.toIntermediateField ⊔ normalClosure ℚ L Qbar

lemma join_exists (F : Level) (L : Type*) [Field L] [NumberField L] :
    ∃ E, Join F E L := by
  obtain ⟨E,e⟩ := F.exists_sup_field (normalLayer L)
  refine ⟨E,?_⟩
  unfold Join
  rw [e]
  rfl

variable (h : Join F E L)

def Join.inc (h : Join F E L) : F →ₐ[ℚ] E :=
  inclusion (show F.field.toIntermediateField ≤ E.field.toIntermediateField from
    le_sup_left.trans h.ge)

def Join.into (h : Join F E L) (φ : L →ₐ[ℚ] Qbar) : L →ₐ[ℚ] E :=
  φ.codRestrict E.field.toIntermediateField.toSubalgebra (fun x =>
    (φ.fieldRange_le_normalClosure.trans (le_sup_right.trans h.ge)) ⟨x,rfl⟩)

variable [Algebra K L] [IsGalois K L]

lemma Join.relative (h : Join F E L) (hc : Contains F K) (ht : TameOver K L N) :
    letI := h.inc.toAlgebra
    TameOver F E N := by
  let _ := h.inc.toAlgebra
  have hg : IsGalois F E := IsGalois.tower_top_of_isGalois ℚ F E
  apply tameOver_of_kill
  intro P σ test
  let τ := σ.restrictScalars ℚ
  have hfix : E.field.toIntermediateField ≤ IntermediateField.lift (fixedBy τ) := by
    apply h.le.trans
    apply sup_le
    · intro x hx
      apply (mem_lift (h.inc ⟨x,hx⟩)).mpr
      exact σ.commutes (⟨x,hx⟩ : F)
    rw [normalClosure_le_iff]
    intro φ x hx
    obtain ⟨y,rfl⟩ := hx
    apply (mem_lift (h.into φ y)).mpr
    apply fix_embedding ht (h.into φ).toRingHom test _ y
    intro a
    let f := φ.comp (IsScalarTower.toAlgHom ℚ K L)
    have ha : f a ∈ F.field.toIntermediateField := hc (f.fieldRange_le_normalClosure ⟨a,rfl⟩)
    exact σ.commutes (⟨f a,ha⟩ : F)
  apply AlgEquiv.ext
  intro x
  exact (mem_lift x).mp (hfix x.property)

#print axioms ground_exists
#print axioms Join.relative

end Harbater
