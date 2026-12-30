module
public import Harbater.Breaks

@[expose] public noncomputable section
namespace Harbater
open Tame Real NumberField
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Window Filter Guard
variable {F E : Level} {m n : ℕ} {S : Support}
open MulAction
variable {T : Finset Nat.Primes} {N : ℕ}

def slotsAt (F : Level) (m : ℕ) (T : Finset Nat.Primes) : Option T → ℕ
  | none => 2
  | some p => (if p.val ∈ smallSet m then Nat.card F.G else 0) + 2

def overhead (F : Level) (m : ℕ) : ℕ := (smallSet m).card * Nat.card F.G

lemma slots_sum (F : Level) (m : ℕ) (T : Finset Nat.Primes) :
    ∑ p, slotsAt F m T p ≤ overhead F m + 2*(T.card+1) := by
  rw [Fintype.sum_option]
  have s : (∑ p : T, slotsAt F m T (some p)) =
      ∑ p ∈ T, ((if p ∈ smallSet m then Nat.card F.G else 0) + 2) := by
    conv_rhs => rw [← Finset.sum_attach]
    simp only [Finset.univ_eq_attach,slotsAt]
  rw [s,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul]
  have h := Nat.mul_le_mul_right (Nat.card F.G) (Finset.card_le_card
    (show T.filter (· ∈ smallSet m) ⊆ smallSet m from fun p hp => (Finset.mem_filter.mp hp).2))
  unfold overhead
  simp only [slotsAt]
  omega

lemma infinity_rank (v : IPlace E) :
    Group.rank (stabilizer E.G (Place.infinite v)) ≤ 1 := by
  let D := stabilizer E.G (Place.infinite v)
  have e (g : E.G) : g ∈ D ↔ g = 1 ∨ g = v.conjOver ℚ := by
    rw [show D = _ from rfl, mem_stabilizer_iff, Place.smul_infinite,
      Place.infinite.injEq, IPlace.smul_eq_iff]
  let t : D := ⟨v.conjOver ℚ,(e _).mpr (Or.inr rfl)⟩
  have : IsCyclic D := by
    refine ⟨t,fun g => ?_⟩
    rcases (e _).mp g.property with he|he
    · exact ⟨0,by change t ^ (0:ℤ) = g; rw [zpow_zero]; exact Subtype.ext he.symm⟩
    · exact ⟨1,by change t ^ (1:ℤ) = g; rw [zpow_one]; exact Subtype.ext he.symm⟩
  exact rank_one (G:=D)

variable [Algebra F E] [IsGalois F E]

lemma Threshold.small (hm : Threshold F m) (ht : TameOver F E N)
    (p : Option T) (w : Points E T p) :
    Group.rank (stabilizer E.G w) ≤ slotsAt F m T p := by
  rw [fibre_stab]
  rcases w with ⟨w,hw⟩
  cases w with
  | infinite v =>
    cases p
    · exact (infinity_rank v).trans (by change 1 ≤ 2; decide)
    · cases hw
  | finite v =>
    cases p with
    | none => cases hw
    | some p =>
      have h : v.p = p.val := Place.finite.inj ((congrArg Place.finite v.below_rat).symm.trans hw)
      have e : stabilizer E.G (Place.finite v) = v.decompOver ℚ := by
        ext g
        rw [mem_stabilizer_iff, Place.smul_finite, Place.finite.injEq, FPlace.mem_decompOver]
      change Group.rank (stabilizer E.G (Place.finite v)) ≤ _
      rw [e,slotsAt,← h]
      split
      · exact decomp_over ht v
      next h' =>
        rw [zero_add]
        exact decomp_of_cyclic v.toPrime (tame_inertia_base ht v (hm.clean _
          (by rw [FPlace.p_below]; exact not_le.mp (mt (mem_smallSet ..).mpr h'))))

def groundPoints (hm : Threshold F m) (ht : TameOver F E N) (T : Finset Nat.Primes) :
    PointData E.G (Points E T) (slotsAt F m T) where
  base p := Classical.ofNonempty
  cover p w := by
    let u : Points E T p := Classical.ofNonempty
    obtain ⟨g,hg⟩ := Place.exists_smul_eq (u.property.trans w.property.symm)
    exact ⟨g,Subtype.ext hg⟩
  small p := hm.small ht p _

#print axioms groundPoints
#print axioms slots_sum

end Harbater
