module
public import Harbater.Maximal
public import Harbater.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree

@[expose] public noncomputable section
namespace Harbater.Relations
open Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Tame Function Subgroup
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.GalAbs
open scoped LocalNorm PlaceNorm
variable {K : Type} [Field K] [NumberField K] {S : Finset (PrimePlace K)}
open scoped NumberField
variable [Places K]
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2300000

def remove (S : Finset (PrimePlace K)) (v : FPlace K) : Subgroup (GalAbs v.Completion) :=
  if v.toPrime ∈ S then wild v.p (localInertia v.Completion) else localInertia v.Completion

instance remove_normal (S : Finset (PrimePlace K)) (v : FPlace K) : (remove S v).Normal := by
  unfold remove
  split <;> infer_instance

lemma remove_closed (S : Finset (PrimePlace K)) (v : FPlace K) :
    IsClosed (remove S v : Set (GalAbs v.Completion)) := by
  unfold remove
  split
  · exact wild_closed
  · exact isClosed_localInertia _

lemma remove_le (S : Finset (PrimePlace K)) (v : FPlace K) :
    remove S v ≤ localInertia v.Completion := by
  unfold remove
  split
  · exact wild_le (isClosed_localInertia _)
  · exact le_rfl

variable {E : Type} [Field E] [NumberField E] [Places E] [Algebra K E] [IsGalois K E]

lemma local_test (v : FPlace K) (e : E →ₐ[K] AlgebraicClosure K) :
    (remove S v).map v.loc.toMonoidHom ≤ (GalAbs.quotient e).ker ↔
    (v.toPrime ∉ S → (v.over e).ramificationIdx K = 1) ∧
    ¬ v.p.val ∣ (v.over e).ramificationIdx K := by
  by_cases h : v.toPrime ∈ S
  · rw [remove,ite_eq_left h,and_iff_right (fun hn => (hn h).elim)]
    let f := (GalAbs.quotient e).toMonoidHom.comp v.loc.toMonoidHom
    have op : IsOpen (f.ker : Set (GalAbs v.Completion)) :=
      (quotient_openKer e).preimage v.loc.continuous
    rw [map_le_iff_le_comap]
    change wild _ _ ≤ f.ker ↔ _
    rw [wild_test f op (isClosed_localInertia _),← FPlace.card_inertiaOver,← v.map_inertia e]
    simp only [FPlace.inertia,map_map,f]
  · rw [remove,ite_eq_right h]
    change v.inertia ≤ _ ↔ _
    rw [v.inertia_le_ker_iff]
    exact ⟨fun he => ⟨fun _ => he,by rw [he];exact v.p.prop.not_dvd_one⟩,fun hs => hs.1 h⟩

lemma admissible_iff (e : E →ₐ[K] AlgebraicClosure K) :
    Admissible K S E ↔ ∀ v : FPlace K,
    (remove S v).map v.loc.toMonoidHom ≤ (GalAbs.quotient e).ker := by
  simp only [local_test]
  constructor
  · intro h v
    let w := v.over e
    have hw : w.asIdeal.LiesOver v.asIdeal := (w.below_eq_iff v).mp (v.below_over e)
    obtain ⟨hs,ht⟩ := h v.toPrime w.toPrime hw
    refine ⟨hs,fun hd => ht ?_⟩
    rw [ringChar.spec]
    rw [← prime_eq v] at hd
    exact hd
  · intro h u t ht
    obtain ⟨v,rfl⟩ := (FPlace.equivPrime (K:=K)).surjective u
    obtain ⟨w,rfl⟩ := (FPlace.equivPrime (K:=E)).surjective t
    have b := (w.below_eq_iff v).mpr ht
    obtain ⟨σ,hσ⟩ := FPlace.exists_smul_eq ((v.below_over e).trans b.symm)
    have eq : w.ramificationIdx K = (v.over e).ramificationIdx K :=
      hσ ▸ FPlace.ramificationIdx_smul (K:=K) (v.over e) σ
    change (v.toPrime ∉ S → w.ramificationIdx K = 1) ∧
      (w.ramificationIdx K : (𝓞 K) ⧸ v.asIdeal) ≠ 0
    rw [eq,Ne,ringChar.spec]
    have d := (h v).2
    rw [← prime_eq v] at d
    exact ⟨(h v).1,d⟩

#print axioms admissible_iff

end Harbater.Relations
