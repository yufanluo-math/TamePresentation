module
public import Harbater.RankThree
public import Harbater.Closure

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

/-- Count each rational prime only once, even when it splits in K. -/
def rationalize (S : Finset (PrimePlace K)) : Support :=
  S.image fun p => rational ⟨residualPrime p,residualPrime_prime p⟩

lemma product_rationalize (S : Finset (PrimePlace K)) :
    supportProduct (rationalize S) = supportProduct S := by
  simp only [supportProduct,rationalSupport,rationalize,Finset.image_image,
    Function.comp_def,rational_prime]

variable {B : ℝ} {U : Support}

lemma GroundCount.rank (cnt : GroundCount F B) (hb : 0 ≤ B) [Algebra F E] [IsGalois F E]
    (ht : TameOver F E (supportProduct U)) :
    (Group.rank E.G : ℝ) ≤ (4*194 + 8*exp 2*(B+3)) * target (size U) := by
  have hu := size_nonneg U
  refine optimize (by norm_num) (by positivity) hu ?_
  intro n hn
  have hp : 0 < n := by linarith
  have z := Lifting.sharp_rank twoGenerators outerSoluble (by positivity) (cnt E U ht n hn)
  have h := one_le_exp_iff.mpr (show 0 ≤ 2*n by positivity)
  linarith only [z,h]

open Module

def fieldConstant (K : Type*) [Field K] [NumberField K] (B : ℝ) :=
  1 + finrank ℚ K * (4*194 + 8*exp 2*(B+3))

theorem layer_bound (hc : Contains F K) (cnt : GroundCount F B) (hb : 0 ≤ B)
    (S : Finset (PrimePlace K)) [Algebra K L] [IsGalois K L]
    (ht : TameOver K L (supportProduct S)) :
    (Group.rank Gal(L/K) : ℝ) ≤ fieldConstant K B * target (log (supportProduct S)) := by
  obtain ⟨E,h⟩ := join_exists F L
  let _ := h.inc.toAlgebra
  have hg := IsGalois.tower_top_of_isGalois ℚ F E
  have hu : TameOver F E (supportProduct (rationalize S)) := by
    rw [product_rationalize]
    exact h.relative hc ht
  have he := cnt.rank hb hu
  rw [size,product_rationalize] at he
  let _ := (h.into IsAlgClosed.lift).toAlgebra
  have hs : Group.rank Gal(L/K) ≤ 1 + finrank ℚ K * Group.rank E.G :=
    (rank_schreier_tower K L E).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _)
  have ht' : 1 ≤ target (log (supportProduct S)) := target_ge (log_natCast_nonneg _)
  refine (Nat.cast_le.mpr hs).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,fieldConstant,add_mul,one_mul,mul_assoc]
  exact add_le_add ht' (mul_le_mul_of_nonneg_left he (by positivity))

lemma rank_layer (hc : Contains F K) (cnt : GroundCount F B) (hb : 0 ≤ B)
    (S : Finset (PrimePlace K)) (L : FiniteLayer K) (h : GoodLayer K S L) :
    Group.rank Gal(L/K) ≤ ⌊fieldConstant K B * target (log (supportProduct S))⌋₊ := by
  let : NumberField L := NumberField.of_module_finite K L
  have ht : TameOver K L (supportProduct S) := admissible_tameOver S h
  exact Nat.le_floor (layer_bound (L := L) hc cnt hb S ht)

def OrderBound (K : Type*) [Field K] [NumberField K] (C : ℝ) : Prop :=
  ∀ S : Finset (PrimePlace K), GeneratedBy (Gtame K S) ⌊C * target (log (supportProduct S))⌋₊

lemma generates (hc : Contains F K) (cnt : GroundCount F B) (hb : 0 ≤ B) :
    OrderBound K (fieldConstant K B) := fun S =>
  (tame_iff_composites K S _).mpr fun s =>
    rank_layer hc cnt hb S (composite K S s) (composite_good K S s)

lemma fieldConstant_nn (K : Type*) [Field K] [NumberField K] (hb : 0 ≤ B) :
    0 ≤ fieldConstant K B :=
  add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) (add_nonneg hb (by norm_num)))))

abbrev baseFor (K : Type*) [Field K] [NumberField K] := Classical.choose (ground_exists K)
abbrev baseAmount (K : Type*) [Field K] [NumberField K] := Classical.choose (ground_count (baseFor K))

lemma chosen_bound (K : Type*) [Field K] [NumberField K] :
    OrderBound K (fieldConstant K (baseAmount K)) :=
  generates (K := K) (F := baseFor K) (B := baseAmount K) (Classical.choose_spec (ground_exists K))
    (Classical.choose_spec (ground_count (baseFor K))).2
    (Classical.choose_spec (ground_count (baseFor K))).1

theorem upper_generated (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ OrderBound K C :=
  ⟨_,fieldConstant_nn K (Classical.choose_spec (ground_count (baseFor K))).1,chosen_bound K⟩

theorem finite_generation (K : Type*) [Field K] [NumberField K] (S : Finset (PrimePlace K)) :
    TopologicallyFG (Gtame K S) := by
  obtain ⟨_,_,h⟩ := upper_generated K
  exact ⟨_,h S⟩

#print axioms generates
#print axioms layer_bound
#print axioms upper_generated
#print axioms finite_generation

end Harbater
