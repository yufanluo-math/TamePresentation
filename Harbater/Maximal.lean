module
public import Harbater.Deficiency
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
public import Harbater.Generation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalRam

@[expose] public noncomputable section
namespace Harbater.Relations
open Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 280000
open Tame Function Subgroup
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.GalAbs
open scoped LocalNorm PlaceNorm
variable {K : Type} [Field K] [NumberField K] {S : Finset (PrimePlace K)}

def carrier (S : Finset (PrimePlace K)) : Finset Nat.Primes :=
  S.image fun w => ⟨residualPrime w,residualPrime_prime w⟩

lemma carrier_card (S : Finset (PrimePlace K)) :
    (carrier S).card = (rationalSupport S).card := by
  rw [← Finset.card_image_of_injective (carrier S) (f := Subtype.val) Subtype.val_injective]
  simp [carrier,Finset.image_image,rationalSupport,comp_def]

abbrev tameProject (K : Type) [Field K] [NumberField K] (S : Finset (PrimePlace K)) :
    GalAbs K →ₜ* Gtame K S := GalAbs.quotient (tameField K S).val

lemma project_surj (S : Finset (PrimePlace K)) : Surjective (tameProject K S) :=
  quotient_surjective _

lemma project_test (D : Subgroup (GalAbs K)) :
    D ≤ (tameProject K S).ker ↔ ∀ L : TameLayer K S,
      D ≤ (GalAbs.quotient L.val.toIntermediateField.val).ker := by
  simp only [tameProject,quotient_ker_val,← IntermediateField.le_fixedField_iff_le_fixingSubgroup,
    tameField_le_iff]

variable [Places K]

lemma prime_mem (v : FPlace K) (hv : v.toPrime ∈ S) : v.p ∈ carrier S := by
  exact Finset.mem_image.mpr ⟨_,hv,Subtype.ext (prime_eq v)⟩

lemma project_unram (v : FPlace K) (hv : v.toPrime ∉ S) :
    v.inertia ≤ (tameProject K S).ker := by
  apply (project_test _).mpr
  intro L
  let : NumberField L.val := NumberField.of_module_finite K L.val
  let : Places L.val := Places.canonical _
  let e := L.val.toIntermediateField.val
  let w := v.over e
  have ht : Admissible K S L.val := L.prop
  have hw : w.asIdeal.LiesOver v.asIdeal := (w.below_eq_iff v).mp (v.below_over e)
  exact (v.inertia_le_ker_iff e).mpr ((ht v.toPrime w.toPrime hw).1 hv)

omit [Places K] in
theorem tame_lower {d r : ℕ} (h : Presents (Gtame K S) d r) : d ≤ r := by
  let : Places K := Places.canonical K
  exact nonnegative (carrier S) (tameProject K S).toMonoidHom (tameProject K S).continuous
    (project_surj S) (fun v hv => project_unram v (mt (prime_mem v) hv)) h

#print axioms tame_lower

end Harbater.Relations
