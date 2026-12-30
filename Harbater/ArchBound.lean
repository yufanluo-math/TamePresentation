module
public import Harbater.Correction

@[expose] public noncomputable section
namespace Harbater.Relations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.Common BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory
open Tame BSD.GalAbs
open scoped LocalNorm PlaceNorm NumberField
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 930000
variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset (PrimePlace K)} {T : Finset Nat.Primes} {p : Nat.Primes}
open NumberField InfinitePlace

def archNumber (K : Type*) [Field K] [NumberField K] : ℕ :=
  nrRealPlaces K + nrComplexPlaces K

lemma archNumber_pos (K : Type*) [Field K] [NumberField K] : 0 < archNumber K := by
  rw [archNumber,← card_eq_nrRealPlaces_add_nrComplexPlaces]
  exact Fintype.card_pos

lemma real_exists (h : 0 < nrRealPlaces K) : ∃ v : IPlace K, v.IsReal := by
  obtain ⟨⟨w,hw⟩⟩ := Fintype.card_pos_iff.mp h
  obtain ⟨v,rfl⟩ := IPlace.equivInfinite.surjective w
  exact ⟨v,hw⟩

variable [Fintype (IPlace K)]
lemma arch_count : Fintype.card (IPlace K) = archNumber K := by
  rw [archNumber,← card_eq_nrRealPlaces_add_nrComplexPlaces]
  exact Fintype.card_congr IPlace.equivInfinite

variable (A : CRep ℤ (GalS K T)) (r : Ref K) [Finite A] [DiscreteTopology A]

lemma hzero_le {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : CRep ℤ G) [Finite M] : Nat.card (M.H 0) ≤ Nat.card M := by
  rw [Nat.card_congr M.h0Equiv.toEquiv]
  exact Nat.card_le_card_of_injective _ (Subtype.val_injective (p:=(· ∈ M.invariants)))

omit [DiscreteTopology A] in
lemma arch_bound : archProduct A r ≤ Nat.card A ^ archNumber K := by
  rw [← arch_count,archProduct]
  simpa using Finset.prod_le_pow_card (Finset.univ : Finset (IPlace K))
    (fun v => Nat.card ((A.loc r (.infinite v)).H 0)) (Nat.card A)
    (fun v _ => hzero_le (A.loc r (.infinite v)))

lemma save_real (hp : p ∈ T) (hk : KilledBy p.val A)
    (b : SPlace K T → Prop) (v : IPlace K) (hv : v.IsReal) (hb : ¬ b (SPlace.infinite v)) :
    Nat.card (epsilonKernel A r (SupportedOn.prime hp) b) * archProduct A r ≤
      Nat.card A ^ archNumber K := by
  let t (w : IPlace K) := Nat.card ((A.loc r (.infinite w)).H 0)
  have h := epsilon_real A r (SupportedOn.prime hp) b hk v hv hb
  have he : archProduct A r = t v * ∏ w ∈ Finset.univ.erase v, t w :=
    (Finset.mul_prod_erase _ t (Finset.mem_univ v)).symm
  rw [he,← mul_assoc]
  refine (Nat.mul_le_mul h (Finset.prod_le_pow_card (Finset.univ.erase v)
    t (Nat.card A) (fun w _ => hzero_le (A.loc r (.infinite w))))).trans_eq ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,arch_count,
      mul_comm,← pow_succ,Nat.sub_add_cancel (archNumber_pos K)]

omit [DiscreteTopology ↑A] in
lemma save_finite (hp : p ∈ T) (b : SPlace K T → Prop)
    (v : FPlace K) (hv : v.p ∈ T) (hb : ¬ b (SPlace.finite v hv)) :
    Nat.card (epsilonKernel A r (SupportedOn.prime hp) b) * archProduct A r ≤
      Nat.card A ^ archNumber K := by
  rw [epsilon_trivial A r (SupportedOn.prime hp) b v hv hb,one_mul]
  exact arch_bound A r

#print axioms save_real
#print axioms save_finite

end Harbater.Relations
