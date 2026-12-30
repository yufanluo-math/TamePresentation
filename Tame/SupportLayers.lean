module
public import Tame.SupportExact

@[expose] public section

/-! Every finite subextension has precisely the required ramification bounds. -/
open NumberField IsDedekindDomain IntermediateField
open scoped NumberField
namespace Tame

variable {K E L : Type*} [Field K] [Field E] [Field L]
    [NumberField K] [NumberField E] [NumberField L] [Algebra K E] [Algebra K L]
    {S : Finset (PrimePlace K)}

omit [NumberField K] in
theorem Admissible.subextension (hL : Admissible K S L) (φ : E →ₐ[K] L) :
    Admissible K S E := by
  let _ : Algebra E L := φ.toRingHom.toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  intro v w hw
  obtain ⟨P,hP⟩ := (show (w.asIdeal.primesOver (𝓞 L)).Nonempty from Set.nonempty_coe_sort.mp
    (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 L))))
  let Q : PrimePlace L := ⟨P,hP.1,Ideal.ne_bot_of_mem_primesOver w.ne_bot hP⟩
  have hp : Q.asIdeal.LiesOver w.asIdeal := hP.2
  obtain ⟨hu,ht⟩ := hL v Q (Ideal.LiesOver.trans Q.asIdeal w.asIdeal v.asIdeal)
  have he : Q.asIdeal.ramificationIdx (𝓞 K) =
      w.asIdeal.ramificationIdx (𝓞 K) * Q.asIdeal.ramificationIdx (𝓞 E) :=
    Ideal.ramificationIdx_tower w.asIdeal Q.asIdeal
  constructor
  · intro hv
    exact Nat.eq_one_of_dvd_one ⟨_,(hu hv).symm.trans he⟩
  · intro hz
    exact ht (by rw [he,Nat.cast_mul,hz,zero_mul])

variable (K S)
theorem admissible_of_embedding (φ : E →ₐ[K] tameField K S) : Admissible K S E := by
  let e : E →ₐ[K] AlgebraicClosure K := (tameField K S).val.comp φ
  obtain ⟨s,hs⟩ := finite_subfamily (fun i : TameLayer K S => i.val.toIntermediateField)
    e (fun y => (φ y).property)
  have : NumberField (composite K S s) := NumberField.of_module_finite K _
  have hg : Admissible K S (composite K S s) := composite_good K S s
  exact hg.subextension (e.codRestrict (composite K S s).toIntermediateField.toSubalgebra hs)

theorem goodLayer_iff (F : FiniteLayer K) :
    GoodLayer K S F ↔ F.toIntermediateField ≤ tameField K S := by
  refine ⟨fun h => layer_le K S ⟨F,h⟩,fun h => ?_⟩
  have : NumberField F := NumberField.of_module_finite K _
  exact admissible_of_embedding K S (inclusion h)

end Tame
