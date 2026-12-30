module
public import Harbater.RestrictionCount
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ArchSign
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.Defect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard

@[expose] public noncomputable section
namespace Harbater.Relations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.Common BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory
open scoped LocalNorm
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2900000
variable {K : Type} [Field K] [NumberField K] [Places K]
  {T : Finset Nat.Primes} {p : Nat.Primes}
variable (A : CRep ℤ (GalS K T)) (r : Ref K)

lemma card_one {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : CRep ℤ G) : Nat.card (M.H 1) * Nat.card M = Nat.card (M.H 0) * Nat.card M.Z1 := by
  rw [Nat.card_congr M.h0Equiv.toEquiv,Nat.card_congr M.h1Equiv.toEquiv,M.card_H1_mul_card]

lemma finite_one_place [Finite A] [DiscreteTopology A] (v : Place K) :
    Finite (A.loc r v).Z1 := by
  have := finite_H_place v (A.loc r v) 1
  have : Finite (A.loc r v).H1 := Finite.of_equiv _ (A.loc r v).h1Equiv.toEquiv
  exact (A.loc r v).finite_Z1

abbrev locKernel := (A.locH r 2).hom.ker

/-- Exact localization and the compact Euler product, stopping at
the kernel of localization in degree two. -/
lemma card_ker_loc [DiscreteTopology A] (good : Admissible T A) :
    Nat.card (locKernel A r) * Nat.card (A.H 0) * Nat.card (A.localH r 1) =
      Nat.card (A.localH r 0) * Nat.card (A.H 1) * Nat.card (A.Hc r 3) := by
  have := A.finite_Hc r good 1
  have z0 := Nat.card_congr (LinearEquiv.ofInjective (A.locH r 0).hom
    (A.injective_locH_zero r)).toEquiv
  have k2 : locKernel A r = (A.fromCompact r 2).hom.range := Submodule.ext (A.loc_exact₂ r 2).ex
  have ez := PTEuler.card_exact (A.loc_exact₃ r 0)
  have e1 := PTEuler.card_exact (A.loc_exact₁ r 0)
  have e2 := PTEuler.card_exact (A.loc_exact₂ r 1)
  have e3 := PTEuler.card_exact (A.loc_exact₃ r 1)
  have e4 := PTEuler.card_exact (A.loc_exact₁ r 1)
  apply mul_right_cancel₀ (Nat.card_pos (α := A.Hc r 1)).ne'
  rw [mul_assoc (Nat.card (A.localH r 0) * _),mul_comm (Nat.card (A.Hc r 3)),A.euler_compact r good]
  change Nat.card (A.Hc r 1) = Nat.card (A.toCompact r 0).hom.range *
    Nat.card (A.fromCompact r 1).hom.range at e1
  change Nat.card (A.Hc r 2) = Nat.card (A.toCompact r 1).hom.range *
    Nat.card (A.fromCompact r 2).hom.range at e4
  rw [k2,z0,ez,e1,e2,e3,e4]
  exact (show ∀ a b c d e f : ℕ, f*a*(d*e)*(b*c) = a*b*(c*d)*(e*f) from by
    intros; ac_rfl) _ _ _ _ _ _

#print axioms card_ker_loc

variable [Fintype (SPlace K T)]

lemma local_card (i : ℤ) :
    Nat.card (A.localH r i) = ∏ v : SPlace K T, Nat.card ((A.loc r v).H i) :=
  (Nat.card_congr (A.localHEquiv r i).toEquiv).trans Nat.card_pi

lemma local_card_one :
    Nat.card (A.localH r 1) * Nat.card A ^ Fintype.card (SPlace K T) =
      Nat.card (A.localH r 0) * ∏ v : SPlace K T, Nat.card (A.loc r v).Z1 := by
  have e (v : SPlace K T) : Nat.card ((A.loc r v).H 1) * Nat.card A =
      Nat.card ((A.loc r v).H 0) * Nat.card (A.loc r v).Z1 := card_one _
  rw [local_card,local_card]
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
    using Finset.prod_congr (s₁:=Finset.univ) rfl (fun v _ => e v)

private lemma ratios {k h0 h1 l0 l1 m n z w t : ℕ} (ph : h0 ≠ 0) (pl : l0 ≠ 0)
    (e : k * h0 * l1 = l0 * h1 * t) (g : h1 * m = h0 * z) (l : l1 * n = l0 * w) :
    k * m * w = t * z * n := by
  apply mul_right_cancel₀ (mul_ne_zero ph pl)
  calc
    _ = k * h0 * (l0 * w) * m := by ac_rfl
    _ = k * h0 * l1 * n * m := by rw [← l]; ac_rfl
    _ = l0 * (h1 * m) * t * n := by rw [e]; ac_rfl
    _ = _ := by rw [g]; ac_rfl

theorem kernel_product [DiscreteTopology A] (good : Admissible T A) :
    Nat.card (locKernel A r) * Nat.card A * (∏ v : SPlace K T, Nat.card (A.loc r v).Z1) =
      Nat.card (A.Hc r 3) * Nat.card A.Z1 * Nat.card A ^ Fintype.card (SPlace K T) := by
  have := good.finite
  have := A.finite_H_global good 0
  have := A.finite_localH r 0
  exact ratios Nat.card_pos.ne' Nat.card_pos.ne' (card_ker_loc A r good)
    (card_one A) (local_card_one A r)

#print axioms kernel_product

end Harbater.Relations
