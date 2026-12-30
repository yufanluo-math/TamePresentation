module
public import Harbater.RelationLemma
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AmplitudeBasic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Nat.Log

@[expose] public noncomputable section
namespace Harbater.Relations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.Common BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 1800000
open Tame

variable {p : Nat.Primes} {X : Type*} [AddCommGroup X]

/-- The locally computed dimension agrees with finrank for every finite
vector space killed by the prime. Using Nat.log avoids choosing module
instances for cohomology objects in the statements. -/
def dim (p : Nat.Primes) (V : Type*) := Nat.log p.val (Nat.card V)

lemma dim_finrank [Finite X] (k : KilledBy p.val X) :
    letI : Module (ZMod p.val) X := AddCommGroup.zmodModule k
    dim p X = Module.finrank (ZMod p.val) X := by
  let : Module (ZMod p.val) X := AddCommGroup.zmodModule k
  let := Fintype.ofFinite X
  have : Fact p.val.Prime := ⟨p.prop⟩
  change Nat.log p.val (Nat.card X) = _
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod p.val) (V := X),ZMod.card,Nat.log_pow p.prop.one_lt]

lemma card_dim [Finite X] (k : KilledBy p.val X) : Nat.card X = p.val ^ dim p X := by
  let : Module (ZMod p.val) X := AddCommGroup.zmodModule k
  let := Fintype.ofFinite X
  have : Fact p.val.Prime := ⟨p.prop⟩
  rw [dim_finrank k,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod p.val) (V := X),ZMod.card]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : CRep ℤ G} {d r : ℕ}

def chi (p : Nat.Primes) (M : CRep ℤ G) : ℤ :=
  (dim p (M.H 0) : ℤ) - dim p (M.H 1) + dim p (M.H 2)

lemma cohom_card (k : KilledBy p.val M) (i : ℤ) [Finite (M.H i)] :
    Nat.card (M.H i) = p.val ^ dim p (M.H i) :=
  card_dim (M.killedBy_H k i)

lemma dimension_iff [Finite M] [Finite (M.H 0)] [Finite (M.H 1)] [Finite (M.H 2)]
    (k : KilledBy p.val M) :
    ((d:ℤ) - 1) * dim p M + chi p M ≤ (r:ℤ) * dim p M ↔
      Nat.card (M.H 0) * Nat.card (M.H 2) * Nat.card M ^ d ≤
      Nat.card (M.H 1) * Nat.card M ^ (r+1) := by
  rw [cohom_card k 0,cohom_card k 1,cohom_card k 2,card_dim k,
      ← pow_add,← pow_mul,← pow_mul,← pow_add,← pow_add,pow_le_pow_iff_right₀ p.prop.one_lt]
  unfold chi
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ d,Nat.mul_comm _ r,sub_mul,one_mul]
  omega

theorem relations_dim [CompactSpace G] [T2Space G] (gen : GeneratedBy G d)
    (hr : 0 < r)
    (h : ∀ (p : Nat.Primes) (M : CRep ℤ G) [Finite M] [DiscreteTopology M],
      KilledBy p.val M → SimpleModule M →
      Finite (M.H 0) ∧ Finite (M.H 1) ∧ Finite (M.H 2) ∧
      ((d:ℤ) - 1) * dim p M + chi p M ≤ (r:ℤ) * dim p M)
    (π : Fd d →* G) (c : Continuous π) (s : Surjective π) : ClosedNormally π.ker r := by
  refine relation_lemma gen hr ?_ π c s
  intro p M _ _ k a
  obtain ⟨z,o,t,v⟩ := h p M k a
  exact ⟨z,o,t,(dimension_iff k).mp v⟩

#print axioms dim_finrank
#print axioms relations_dim

end Harbater.Relations
