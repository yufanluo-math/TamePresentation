module
public import Harbater.Criterion
public import Harbater.EulerKernel

@[expose] public noncomputable section
namespace Harbater.Relations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.Common BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1800000
open Tame Tame.Lifting Subgroup
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : CRep ℤ G} {d r : ℕ}

omit [IsTopologicalGroup G] in
lemma SimpleModule.prime [Finite M] (h : SimpleModule M) :
    ∃ p : Nat.Primes, KilledBy p.val M := by
  have t := h.1
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd
    (ne_of_gt (Finite.one_lt_card_iff_nontrivial.mpr t))
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' p hd
  let B : AddSubgroup M := {
    carrier := {x | p • x = 0}
    zero_mem' := smul_zero _
    add_mem' := by intro y z hy hz; change p • (y+z) = 0; rw [smul_add,show p • y = 0 from hy,show p • z = 0 from hz,zero_add]
    neg_mem' := by intro y hy; change p • -y = 0; rw [smul_neg,show p • y = 0 from hy,neg_zero] }
  have st : ∀ g : G, ∀ b ∈ B, M.ρ g b ∈ B := by
    intro g b hb
    change p • b = 0 at hb
    change p • M.ρ g b = 0
    rw [← map_nsmul,hb,map_zero]
  have ht : B = ⊤ := by
    rcases h.2 B st with l|l
    · have bx : x ∈ B := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hx])
      rw [l] at bx
      have z : x = 0 := bx
      rw [z,addOrderOf_zero] at hx
      exact False.elim (hp.ne_one hx.symm)
    · exact l
  exact ⟨⟨p,hp⟩,fun y => show y ∈ B from ht.symm ▸ AddSubgroup.mem_top y⟩

/-- The numerical hypothesis for arbitrary d and r. In terms of
dimensions it is (d − 1) dim M + χ₂(G,M) ≤ r dim M. -/
def RelationHyp (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (d r : ℕ) : Prop :=
  ∀ (p : Nat.Primes) (M : CRep ℤ G) [Finite M] [DiscreteTopology M],
    KilledBy p.val M → SimpleModule M →
    Finite (M.H 0) ∧ Finite (M.H 1) ∧ Finite (M.H 2) ∧
      Nat.card (M.H 0) * Nat.card (M.H 2) * Nat.card M ^ d ≤
        Nat.card (M.H 1) * Nat.card M ^ (r+1)

lemma relation_count (h : RelationHyp G d r) [Finite M] [DiscreteTopology M]
    (s : SimpleModule M) : Finite (M.H 2) ∧ Nat.card (M.H 2) * Nat.card M ^ d ≤
      Nat.card M ^ r * Nat.card M.Z1 := by
  obtain ⟨p,hp⟩ := s.prime
  obtain ⟨f0,_,f2,le⟩ := h p M hp s
  refine ⟨f2,le_of_mul_le_mul_left ?_ (Nat.card_pos (α:=M.H 0))⟩
  rw [mul_assoc,pow_succ',← mul_assoc (Nat.card (M.H 1)),card_one] at le
  exact le.trans_eq (by ac_rfl)

theorem relation_lemma [CompactSpace G] [T2Space G] (gen : GeneratedBy G d)
    (hr : 0 < r) (h : RelationHyp G d r) (π : Fd d →* G) (c : Continuous π) (s : Surjective π) :
    ClosedNormally π.ker r := by
  let φ : Fd d →ₜ* G := ⟨π,c⟩
  have count : Counts φ.ker r := by
    intro Q _ _ f hf ho A an ha _ ab comm
    let : (φ.ker.map f).Normal := Subgroup.Normal.map inferInstance f hf
    obtain ⟨M,dis,⟨L⟩⟩ := model_exists (φ:=φ) s ho ab comm
    have : Finite M := Finite.of_equiv _ L.e
    have : Finite M.Z1 := finite_crossed gen
    obtain ⟨fin,bd⟩ := relation_count h (L.simple hf ha)
    have e := L.count (d:=d) ⟨_,generates _⟩ s ho (I:=φ.ker.map f) rfl
    apply le_of_mul_le_mul_right _ (Nat.card_pos (α:=M.Z1))
    rw [Nat.card_congr L.e] at e ⊢
    exact e.trans bd
  exact closed_normal hr count (isClosed_eq c continuous_const)

#print axioms SimpleModule.prime
#print axioms relation_lemma

end Harbater.Relations
