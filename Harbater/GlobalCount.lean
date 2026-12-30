module
public import Harbater.TestPlaces
public import Harbater.OtherPlaces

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
variable [Fintype (SPlace K T)]

lemma split_kernel (A : CRep ℤ (GalS K T)) (r : Ref K) (b : SPlace K T → Prop)
    [DiscreteTopology A] (good : Common.Admissible T A) :
    Nat.card (locKernel A r) * Nat.card A *
      ((∏ v : Subtype b, Nat.card (A.loc r v.val).Z1) *
       (∏ v : Other b, Nat.card (A.loc r v.val).Z1)) =
    Nat.card (otherMap A r b).range * Nat.card (otherCoker A r b) *
      Nat.card A.Z1 * (Nat.card A ^ Fintype.card (Subtype b) * Nat.card A ^ Fintype.card (Other b)) := by
  have hp : Nat.card A ^ Fintype.card (Subtype b) * Nat.card A ^ Fintype.card (Other b) =
      Nat.card A ^ Fintype.card (SPlace K T) := by
    simpa only [Finset.prod_const,Finset.card_univ] using
      Fintype.prod_subtype_mul_prod_subtype b (fun _ => Nat.card A)
  have hz := Fintype.prod_subtype_mul_prod_subtype b (fun v => Nat.card (A.loc r v).Z1)
  rw [hz,← other_card,hp,kernel_product A r good]

private lemma combine_estimates {a m w z l u i r k v c e s t : ℕ}
    (pw : w ≠ 0) (ps : s ≠ 0) (pr : r ≠ 0) (pu : u ≠ 0)
    (hb : a * w * s ≤ i * z * l)
    (hi : i * r ≤ k * v)
    (hk : k * m * (l * u) = r * c * w * (s * t))
    (he : t * v ≤ u * e) :
    a * m ≤ z * c * e := by
  apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero
    (mul_ne_zero (mul_ne_zero pw ps) (mul_ne_zero pr pu)))
  calc
    _ = (a*w*s) * (m*r*u) := by ac_rfl
    _ ≤ (i*z*l) * (m*r*u) := Nat.mul_le_mul_right _ hb
    _ = (i*r) * (z*l*m*u) := by ac_rfl
    _ ≤ (k*v) * (z*l*m*u) := Nat.mul_le_mul_right _ hi
    _ = k*m*(l*u)*(v*z) := by ac_rfl
    _ = t*v*(r*c*w*s*z) := by rw [hk]; ac_rfl
    _ ≤ u*e*(r*c*w*s*z) := Nat.mul_le_mul_right _ he
    _ = _ := by ac_rfl

/-- Relative Euler estimate, leaving only the local Euler factors away
from the test places and a compact degree-three quotient. -/
theorem global_count {M : CRep ℤ (Gtame K S)} [Finite M] [DiscreteTopology M]
    (h : carrier S ⊆ T) (hp : p ∈ T) (hk : KilledBy p.val M)
    (e : ℕ)
    (he : let A := M.res (restrictTame h)
          let b := testAt (T:=T) S p
          let r := Ref.canon K
          Nat.card A ^ Fintype.card (Other b) * Nat.card (OtherH A r b) ≤
            (∏ v : Other b, Nat.card (A.loc r v.val).Z1) * e) :
    Finite (M.H 2) ∧ Nat.card (M.H 2) * Nat.card M ≤
      Nat.card M.Z1 * Nat.card (otherCoker (M.res (restrictTame h)) (Ref.canon K)
        (testAt (T:=T) S p)) * e := by
  let A := M.res (restrictTame h)
  let r := Ref.canon K
  let b := testAt (T:=T) S p
  have good : Common.Admissible T A := hk.admissible (SupportedOn.prime hp)
  have f2 := A.finite_H_global good 2
  have f3 := A.finite_Hc r good 3
  have f1 := A.finite_H1_global good
  have fz := A.finite_Z1
  have lf (v : Test S T p) : Finite (A.res (localMap v)).Z1 :=
    finite_one_place A r _
  obtain ⟨fin,hb⟩ := restriction_count (localMap (S:=S) (T:=T) (p:=p)) part
    (restrictTame_surj h) (fun v => (test_locals h hk v).some) (test_detect h hk)
  let U : AddSubgroup (A.H 2) := (M.restH (restrictTame h) 2).hom.range.toAddSubgroup
  have hi := other_bound A r b U (by
    rintro _ ⟨x,rfl⟩ v hv
    exact test_vanishes h hk ⟨v,hv⟩ x)
  have pu : (∏ v : Other b, Nat.card (A.loc r v.val).Z1) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    have := finite_one_place A r v.val
    exact Nat.card_pos.ne'
  exact ⟨fin,combine_estimates (Nat.card_pos (α:=A.Z1)).ne' (pow_ne_zero _ Nat.card_pos.ne')
    (Nat.card_pos (α:=(otherMap A r b).range)).ne' pu hb hi (split_kernel A r b good) he⟩

#print axioms global_count

end Harbater.Relations
