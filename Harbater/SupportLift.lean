module
public import Harbater.Conductor
public import Tame.PrimesAbove

@[expose] public noncomputable section
namespace Harbater
open Tame Real NumberField
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open IntermediateField Module IsDedekindDomain
open scoped IntermediateField
variable {K : Type*} [Field K] [NumberField K]
variable {s : Finset ℕ} {S : Finset (PrimePlace K)} {d : ℕ}

lemma support_exact (K : Type*) [Field K] [NumberField K] (hs : oddPrimes s) :
    rationalSupport (overSupport K s) = s := by
  apply Finset.Subset.antisymm (support_subset K s)
  intro p hp
  let v := rational ⟨p,(hs p hp).1⟩
  obtain ⟨⟨P,hP,hv⟩⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 K)
  let w : PrimePlace K := ⟨P,hP,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have hw : w.asIdeal.LiesOver v.asIdeal := hv
  have h := (residualPrime_over v w).trans (rational_prime ⟨p,(hs p hp).1⟩)
  exact Finset.mem_image.mpr ⟨w,(mem_overSupport K w s).mpr (h.symm ▸ hp),h⟩

lemma relative_admissible {E : Type*} [Field E] [NumberField E] [Algebra K E]
    (hs : oddPrimes s) (ht : TameOver K E (∏ p ∈ s, p)) :
    Admissible K (overSupport K s) E := by
  intro v w hw
  obtain ⟨he,hr⟩ := ht v w hw
  refine ⟨fun h => hr.resolve_right ?_,he⟩
  rw [mem_prime_iff,(residualPrime_prime v).prime.dvd_finsetProd_iff]
  rintro ⟨q,hq,hd⟩
  have hq' := (Nat.prime_dvd_prime_iff_eq (residualPrime_prime v) (hs q hq).1).mp hd
  exact h ((mem_overSupport K v s).mpr (hq'.symm ▸ hq))

lemma layer_le_generated (h : GeneratedBy (Gtame K S) d)
    (L : FiniteLayer K) (hL : GoodLayer K S L) : Group.rank Gal(L/K) ≤ d := by
  let t : TameLayer K S := ⟨L,hL⟩
  let u : Finset (TameLayer K S) := {t}
  let e : L →ₐ[K] composite K S u :=
    inclusion (composite_contains K S u (i := t) (Finset.mem_singleton_self t))
  exact (rank_le_of_embedding e).trans ((tame_iff_composites K S d).mp h u)

#print axioms support_exact
#print axioms relative_admissible
#print axioms layer_le_generated

end Harbater
