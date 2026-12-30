module
public import Harbater.Change
public import Harbater.SupportLift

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

theorem two_lower (hs : oddPrimes s) (h : GeneratedBy (Gtame K (overSupport K s)) d) :
    2^s.card ≤ finrank ℚ K * 2^d := by
  let N := ∏ p ∈ s, p
  have hN : Squarefree N := squarefree_set s hs
  have : NeZero N := ⟨hN.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure K) N
  let B := ℚ⟮ζ⟯
  let E := K⟮ζ⟯
  have cB : IsCyclotomicExtension {N} ℚ B := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have cE : IsCyclotomicExtension {N} K E := hζ.intermediateField_adjoin_isCyclotomicExtension K
  have gB : IsGalois ℚ B := IsCyclotomicExtension.isGalois {N} ℚ B
  have gE : IsGalois K E := IsCyclotomicExtension.isGalois {N} K E
  have nB : NumberField B := IsCyclotomicExtension.numberField {N} ℚ B
  have nE : NumberField E := IsCyclotomicExtension.numberField {N} K E
  have j : Joint (includeRoot K ζ) K := joint_root K ζ
  have ht : TameOver K E N := j.tame (squarefree_tame hN)
  have hr : Admissible K (overSupport K s) E := relative_admissible hs ht
  let L : FiniteLayer K :=
    { toIntermediateField := E
      finiteDimensional := inferInstanceAs (FiniteDimensional K E)
      isGalois := gE }
  have gd : Group.rank Gal(E/K) ≤ d := layer_le_generated h L hr
  exact (sign_count s hs).trans ((j.rank (N:=N)).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) gd)))

theorem lower_additive (hs : oddPrimes s) (h : GeneratedBy (Gtame K (overSupport K s)) d) :
    s.card ≤ d + finrank ℚ K := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add,mul_comm]
  exact (two_lower hs h).trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le)

#print axioms two_lower
#print axioms lower_additive

end Harbater
