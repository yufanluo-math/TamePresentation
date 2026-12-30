module
public import Harbater.AtFinite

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
open BSD.Common
open Set

lemma profinite_test {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D] {A B : Subgroup D} [B.Normal]
    (hb : IsClosed (B : Set D)) (h : ∀ N : Subgroup D, N.Normal → IsOpen (N : Set D) →
      B ≤ N → A ≤ N) : A ≤ B := by
  intro a ha
  apply (show a ∈ _root_.closure (B : Set D) → a ∈ B by rw [hb.closure_eq]; exact id)
  apply _root_.mem_closure_iff.mpr
  intro W op hw
  obtain ⟨U,hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (op.preimage (continuous_const.mul continuous_id : Continuous (fun z : D => a*z)))
    (show a*1 ∈ W from by simpa using hw)
  have he := h (B ⊔ U.toSubgroup) inferInstance
    (Subgroup.isOpen_mono le_sup_right U.toOpenSubgroup.isOpen) le_sup_left ha
  obtain ⟨b,hb',u,hu',e⟩ := mem_sup_of_normal_left.mp he
  have hn := hu (U.toSubgroup.inv_mem hu')
  change a*u⁻¹ ∈ W at hn
  exact ⟨b,by rwa [← e,mul_inv_cancel_right] at hn,hb'⟩

lemma remove_project (S : Finset (PrimePlace K)) (v : FPlace K) :
    (remove S v).map v.loc.toMonoidHom ≤ (tameProject K S).ker := by
  apply (project_test _).mpr
  intro L
  let : NumberField L.val := NumberField.of_module_finite K L.val
  let : Places L.val := Places.canonical _
  exact (admissible_iff L.val.toIntermediateField.val).mp L.prop v

lemma tame_smallest {N : Subgroup (GalAbs K)} [N.Normal] (hn : IsClosed (N : Set (GalAbs K)))
    (h : ∀ v : FPlace K, (remove S v).map v.loc.toMonoidHom ≤ N) :
    (tameProject K S).ker ≤ N := by
  apply profinite_test hn
  intro P hp op l
  obtain ⟨L,rfl⟩ := GalAbs.exists_quotient_ker_eq P op
  let : NumberField L := NumberField.of_module_finite K L
  let : Places L := Places.canonical _
  have good : GoodLayer K S L := (admissible_iff L.val).mpr fun v => (h v).trans l
  exact (project_test _).mp le_rfl ⟨L,good⟩

variable {T : Finset Nat.Primes}

def restrictTame (h : carrier S ⊆ T) : GalS K T →ₜ* Gtame K S :=
  GalRam.lift (tameProject K S) (fun v hv => project_unram v fun h' => hv (h (prime_mem v h')))

lemma restrictTame_surj (h : carrier S ⊆ T) : Surjective (restrictTame h) := by
  intro x
  obtain ⟨a,rfl⟩ := project_surj S x
  exact ⟨GalS.proj K T a,rfl⟩

abbrev atPrimeMap (T : Finset Nat.Primes) (v : FPlace K) :=
  GalS.loc T (Ref.canon K) (.finite v)

lemma removed (h : carrier S ⊆ T) (v : FPlace K) :
    (remove S v).map (atPrimeMap T v).toMonoidHom ≤ (restrictTame h).ker := by
  rintro _ ⟨x,hx,rfl⟩
  exact remove_project S v (mem_map_of_mem _ hx)

theorem inertia_generates (h : carrier S ⊆ T) {N : Subgroup (GalS K T)} [N.Normal]
    (hn : IsClosed (N : Set (GalS K T)))
    (kill : ∀ v : FPlace K, v.p ∈ T → (remove S v).map (atPrimeMap T v).toMonoidHom ≤ N) :
    (restrictTame h).ker ≤ N := by
  have le : (tameProject K S).ker ≤ N.comap (GalS.proj K T).toMonoidHom := by
    apply tame_smallest (hn.preimage (GalS.proj K T).continuous)
    intro v
    by_cases hv : v.p ∈ T
    · exact map_le_iff_le_comap.mp (by rw [map_map]; exact kill v hv)
    · exact (map_mono (remove_le S v)).trans ((GalRam.inertia_proj v hv).trans
        (fun x hx => show GalS.proj K T x ∈ N by rw [show GalS.proj K T x = 1 from hx];exact N.one_mem))
  intro a ha
  obtain ⟨x,rfl⟩ := GalRam.proj_surjective K T a
  exact le ha

#print axioms removed
#print axioms inertia_generates

end Harbater.Relations
