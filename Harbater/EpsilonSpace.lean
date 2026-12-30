module
public import Harbater.FpDimension
public import Harbater.EulerEstimate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Devissage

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
open scoped LocalNorm
open CRep.TopDuality
variable {K : Type} [Field K] [NumberField K] [Places K]
  {T : Finset Nat.Primes} {p : Nat.Primes} {S : Finset (PrimePlace K)}

variable (A : CRep ℤ (GalS K T)) (r : Ref K) (hp : p ∈ T) (b : SPlace K T → Prop)

/-- The kernel of restriction to ordinary degree zero away from p and
Tate degree zero at the archimedean places. -/
def epsilonSpace : AddSubgroup (A ⟶ muS K p.val (SupportedOn.prime hp)) where
  carrier := {f | ∀ v : SPlace K T, ¬ b v →
    tateZero A r (SupportedOn.prime hp) f v.val}
  zero_mem' := by
    rintro ⟨w|w,hw⟩ _
    · exact fun _ => rfl
    · exact fun _ _ => ⟨0,fun x => by simp⟩
  add_mem' := by
    rintro f g hf hg ⟨w|w,hw⟩ h
    · intro x
      exact (congrArg₂ (· + ·) (hf ⟨_,hw⟩ h x) (hg ⟨_,hw⟩ h x)).trans (add_zero _)
    · intro s hs
      obtain ⟨u,hu⟩ := hf ⟨_,hw⟩ h s hs
      obtain ⟨v,hv⟩ := hg ⟨_,hw⟩ h s hs
      refine ⟨u+v,fun x => ?_⟩
      change f x + g x = _
      rw [hu,hv,AddMonoidHom.add_apply,AddMonoidHom.add_apply,map_add]
      abel
  neg_mem' := by
    rintro f hf ⟨w|w,hw⟩ h
    · intro x
      exact (congrArg Neg.neg (hf ⟨_,hw⟩ h x)).trans neg_zero
    · intro s hs
      obtain ⟨u,hu⟩ := hf ⟨_,hw⟩ h s hs
      refine ⟨-u,fun x => ?_⟩
      change -(f x) = _
      rw [hu,AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_neg]
      abel

theorem epsilon_finite [Finite A] : Finite (epsilonSpace A r hp b) := by
  let D := muS K p.val (SupportedOn.prime hp)
  let f (u : epsilonSpace A r hp b) (x : A) : D := u.val x
  exact Finite.of_injective f fun u v e => Subtype.ext (hom_ext (fun x => congrFun e x))

lemma killed_epsilon (k : KilledBy p.val A) : KilledBy p.val (epsilonSpace A r hp b) := by
  intro f
  apply Subtype.ext
  change p.val • f.val = 0
  have e : p.val • 𝟙 A = 0 := CRep.killedBy_iff.mp k
  have h := congrArg (· ≫ f.val) e
  rwa [Preadditive.nsmul_comp,Category.id_comp,Limits.zero_comp] at h

theorem epsilon_card [Finite A] (k : KilledBy p.val A) :
    Nat.card (epsilonKernel A r (SupportedOn.prime hp) b) =
      p.val ^ dim p (epsilonSpace A r hp b) := by
  have := epsilon_finite A r hp b
  exact card_dim (X := epsilonSpace A r hp b) (killed_epsilon A r hp b k)

#print axioms epsilon_card

end Harbater.Relations
