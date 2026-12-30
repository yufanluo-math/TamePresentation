module
public import Harbater.Chinese
public import Harbater.Imaginary
public import Mathlib.NumberTheory.Cyclotomic.Gal

@[expose] public noncomputable section
namespace Harbater
open Tame Real NumberField
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open IntermediateField Module
open scoped IntermediateField
attribute [local instance] Ideal.Quotient.field
variable {N : ℕ} [NeZero N] {B K E : Type*} [Field B] [NumberField B] [IsGalois ℚ B]
  [Field K] [NumberField K] [Field E] [NumberField E]

lemma squarefree_tame (hs : Squarefree N) [IsCyclotomicExtension {N} ℚ B] :
    TameOver ℚ B N := by
  intro v w hv
  have hp := residualPrime_prime v
  let p := residualPrime v
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have := over_int w hp (residualPrime_over v w)
  rw [← inertia_card v w,inertia_int w hp]
  by_cases h : p ∣ N
  · refine ⟨?_,.inr ((mem_prime_iff v N).mpr h)⟩
    obtain ⟨m,hm⟩ := h
    have he : ¬p ∣ m := by
      intro hd
      exact Nat.squarefree_iff_prime_squarefree.mp hs p hp
        (by rw [hm]; exact mul_dvd_mul dvd_rfl hd)
    rw [IsCyclotomicExtension.Rat.ramificationIdx_eq N B w.asIdeal (k:=0)
      (m:=m) (by simpa using hm) he, pow_zero,one_mul,
      ← map_natCast (Ideal.Quotient.mk v.asIdeal),Ne,Ideal.Quotient.eq_zero_iff_mem,mem_prime_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos (by decide))
  · rw [IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p B w.asIdeal h]
    simp

lemma squarefree_set (s : Finset ℕ) (hs : oddPrimes s) : Squarefree (∏ p ∈ s, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq he =>
    Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp).1 (hs q hq).1).mpr he))
    fun p hp => (hs p hp).1.prime.squarefree

#print axioms squarefree_tame
#print axioms squarefree_set

end Harbater
