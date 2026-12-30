module
public import Harbater.RelationLemma
public import Harbater.EulerEstimate
public import Harbater.Generation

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

/-- The upper bound on the difference of relation and generator numbers. -/
def allowance {K : Type*} [Field K] [NumberField K] (S : Finset (PrimePlace K)) : ℕ :=
  if 0 < nrRealPlaces K ∨ 2 ≤ (rationalSupport S).card then archNumber K - 1 else archNumber K

lemma another_prime (many : 2 ≤ (rationalSupport S).card) (p : Nat.Primes) :
    ∃ v : FPlace K, v.toPrime ∈ S ∧ v.p ≠ p := by
  by_contra h
  have small : carrier S ⊆ {p} := by
    intro q hq
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v,rfl⟩ := (FPlace.equivPrime (K:=K)).surjective w
    have ve : v.p = p := by by_contra ne; exact h ⟨v,hw,ne⟩
    exact Finset.mem_singleton.mpr ((Subtype.ext (prime_eq v)).trans ve)
  have one := Finset.card_le_card small
  rw [carrier_card,Finset.card_singleton] at one
  omega

omit [Places K] in
theorem tame_euler (S : Finset (PrimePlace K)) :
    EulerBound (Gtame K S) (allowance S) := by
  let : Places K := Places.canonical K
  let := Fintype.ofFinite (IPlace K)
  intro M fm dm simple
  obtain ⟨p,hp⟩ := simple.prime
  obtain ⟨fin,h⟩ := raw_euler M hp
  have b : correction M p ≤ Nat.card M ^ (allowance S + 1) := by
    unfold allowance
    split
    · rename_i good
      rw [Nat.sub_add_cancel (archNumber_pos _)]
      exact correction_strong M hp (good.imp_right fun m => another_prime m p)
    · exact correction_bound M hp
  refine ⟨fin,le_of_mul_le_mul_right ?_ (Nat.card_pos (α:=M))⟩
  exact h.trans ((Nat.mul_le_mul_left _ b).trans_eq (by rw [pow_succ,mul_assoc]))

omit [Places K] in
theorem finite_presentation (K : Type) [Field K] [NumberField K] (S : Finset (PrimePlace K)) :
    Presents (Gtame K S) (generatorNumber K S) (generatorNumber K S + allowance S) :=
  criterion (generatorNumber_spec K S) (tame_euler S)

variable (K : Type) [Field K] [NumberField K] (S : Finset (PrimePlace K))

lemma exists_relations : ∃ r : ℕ, Presents (Gtame K S) (generatorNumber K S) r :=
  ⟨_,finite_presentation K S⟩

def relationNumber : ℕ := Nat.find (exists_relations K S)

lemma relation_spec : Presents (Gtame K S) (generatorNumber K S) (relationNumber K S) :=
  Nat.find_spec (exists_relations K S)

lemma relation_min {r : ℕ} (h : Presents (Gtame K S) (generatorNumber K S) r) :
    relationNumber K S ≤ r := Nat.find_min' (exists_relations K S) h

/-- Theorem B. The first conjunct provides an actual finite presentation;
the other two inequalities use the same generator and relation minima. -/
theorem theorem_B :
    Presents (Gtame K S) (generatorNumber K S) (relationNumber K S) ∧
    generatorNumber K S ≤ relationNumber K S ∧
    relationNumber K S ≤ generatorNumber K S +
      if 0 < nrRealPlaces K ∨ 2 ≤ (rationalSupport S).card
      then (nrRealPlaces K + nrComplexPlaces K) - 1
      else nrRealPlaces K + nrComplexPlaces K :=
  ⟨relation_spec K S,tame_lower (relation_spec K S),relation_min K S (finite_presentation K S)⟩

#print axioms tame_euler
#print axioms finite_presentation
#print axioms relation_min
#print axioms theorem_B

theorem rational_balanced (S : Finset (PrimePlace ℚ)) :
    relationNumber ℚ S = generatorNumber ℚ S ∧
    Presents (Gtame ℚ S) (generatorNumber ℚ S) (generatorNumber ℚ S) := by
  obtain ⟨pr,l,u⟩ := theorem_B ℚ S
  have e := card_add_two_mul_card_eq_rank ℚ
  rw [Module.finrank_self] at e
  rw [ite_eq_left (Or.inl (by omega : 0 < nrRealPlaces ℚ))] at u
  have eq : relationNumber ℚ S = generatorNumber ℚ S := by omega
  exact ⟨eq,eq ▸ pr⟩

#print axioms rational_balanced
#check @theorem_B
#check @tame_euler
#check @rational_balanced
#check @proposition_chi

end Harbater.Relations
