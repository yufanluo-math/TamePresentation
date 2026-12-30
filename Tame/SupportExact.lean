module
public import Tame.Descent

@[expose] public section

/-! The compositum has the original prime-ideal support, even when
another place over the same rational prime is allowed to ramify. -/
open NumberField IsDedekindDomain IntermediateField
open scoped NumberField
namespace Tame

variable {K E L : Type*} [Field K] [Field E] [Field L]
    [NumberField K] [NumberField E] [NumberField L] [Algebra K E] [IsGalois K E]
    {S : Finset (PrimePlace K)}

omit [NumberField L] in
theorem fix_outside [Algebra K L] (φ : E →ₐ[K] L) (hE : Admissible K S E)
    (v : PrimePlace K) (hv : v ∉ S) (P : PrimePlace L) [P.asIdeal.LiesOver v.asIdeal]
    (σ : Gal(L/K)) (hi : σ ∈ P.asIdeal.inertia Gal(L/K)) : ∀ y : E, σ (φ y) = φ y := by
  let _ : Algebra E L := φ.toRingHom.toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  let w := HeightOneSpectrum.under (𝓞 E) P
  have hw : P.asIdeal.LiesOver w.asIdeal := Ideal.over_under _
  have hw' : w.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.tower_bot P.asIdeal _ _
  have hj : σ.restrictNormal E ∈ w.asIdeal.inertia Gal(E/K) := restrict_inertia P hi
  have hz := inertia_pow v w hj
  rw [(hE v w hw').1 hv,pow_one] at hz
  intro y
  change σ (algebraMap E L y) = algebraMap E L y
  rw [← AlgEquiv.restrictNormal_commutes σ E y,hz,AlgEquiv.one_apply]

variable (K S)
theorem composite_good (s : Finset (TameLayer K S)) :
    GoodLayer K S (composite K S s) := by
  let A := composite K S s
  have : NumberField A := NumberField.of_module_finite K _
  change Admissible K S A
  intro v P hP
  have ht : TameOver K A (supportProduct S) := composite_tameOver K S s
  refine ⟨fun hv => ?_,(ht v P hP).1⟩
  rw [← inertia_card v P,Nat.card_eq_one_iff_exists]
  refine ⟨1, fun σ => Subtype.ext ?_⟩
  let f : ↥s → IntermediateField K (AlgebraicClosure K) :=
    fun i => i.val.val.toIntermediateField
  apply eq_one_of_fixed_sup f σ.val
  intro i
  have : FiniteDimensional K (f i) := i.val.val.finiteDimensional
  have : IsGalois K (f i) := i.val.val.isGalois
  have : NumberField (f i) := NumberField.of_module_finite K _
  let e : f i →ₐ[K] A := inclusion (le_iSup f i)
  exact fix_outside e i.val.property v hv P σ.val σ.property

end Tame
