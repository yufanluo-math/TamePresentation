module
public import Harbater.RealOrder
public import Harbater.GlobalCount
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Efface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights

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
set_option maxHeartbeats 630000
variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset (PrimePlace K)} {T : Finset Nat.Primes} {p : Nat.Primes}
lemma complex_factor {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Subsingleton G]
    (M : CRep ℤ G) [Finite M] [DiscreteTopology M] :
    Nat.card M * Nat.card (M.H 2) = Nat.card M.Z1 * Nat.card (M.H 0) := by
  have t : Subsingleton (M.H 1) := M.subsingleton_H_of_subsingleton (by decide)
  have u : Subsingleton (M.H 2) := M.subsingleton_H_of_subsingleton (by decide)
  rw [mul_comm (Nat.card M.Z1),← card_one,Nat.card_unique (α:=M.H 2),Nat.card_unique (α:=M.H 1),mul_one,one_mul]

lemma arch_factor (v : IPlace K) (M : CRep ℤ (GalAbs v.Completion)) [Finite M]
    [DiscreteTopology M] :
    Nat.card M * Nat.card (M.H 2) = Nat.card M.Z1 * Nat.card (M.H 0) := by
  rcases subsingleton_or_nontrivial (GalAbs v.Completion) with sub|nt
  · exact complex_factor M
  · have := CRep.discrete_arch v
    obtain ⟨s,hs⟩ := exists_ne (1 : GalAbs v.Completion)
    exact real_factor (CRep.generates_arch v hs)

lemma finite_factor (v : FPlace K) (M : CRep ℤ (GalAbs v.Completion)) [Finite M]
    [DiscreteTopology M] (hk : KilledBy p.val M) (hv : v.p ≠ p) :
    Nat.card M * Nat.card (M.H 2) = Nat.card M.Z1 := by
  have e : Common.Admissible {p} M :=
    hk.admissible (SupportedOn.prime (Finset.mem_singleton_self p))
  have hn : ‖(Nat.card M : v.Completion)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[v.p] v.Completion),norm_algebraMap,
      norm_one,mul_one,Padic.norm_natCast_eq_one_iff]
    exact e.coprime (by simpa using hv)
  have a := M.euler_local (F:=v.Completion) v.p
  rw [hn,one_pow,one_mul] at a
  have c : Nat.card (M.H 0) * Nat.card (M.H 2) = Nat.card (M.H 1) := by exact_mod_cast a
  have := M.finite_H_local (F:=v.Completion) 0
  apply mul_left_cancel₀ (Nat.card_pos (α:=M.H 0)).ne'
  rw [← card_one,← c]
  ac_rfl

#print axioms arch_factor
#print axioms finite_factor

variable (A : CRep ℤ (GalS K T)) (r : Ref K)
def weight : Place K → ℕ
  | .finite _ => 1
  | .infinite v => Nat.card ((A.loc r (.infinite v)).H 0)

variable [Fintype (IPlace K)] [Fintype (SPlace K T)]
def archProduct := ∏ v : IPlace K, Nat.card ((A.loc r (.infinite v)).H 0)

lemma weight_product (S : Finset (PrimePlace K)) (p : Nat.Primes) :
    archProduct A r = ∏ v : Other (testAt (T:=T) S p), weight A r v.val.val := by
  let j (v : IPlace K) : Other (testAt (T:=T) S p) := ⟨SPlace.infinite v,id⟩
  have hj : Injective j := by
    intro v w h
    exact Place.infinite.inj (congrArg (fun a => a.val.val) h)
  apply Fintype.prod_of_injective j hj
  · rintro ⟨⟨w|w,hw⟩,hv⟩ h
    · rfl
    · exact (h ⟨w,rfl⟩).elim
  · intro v
    rfl

lemma place_product [Finite A] [DiscreteTopology A] (hk : KilledBy p.val A)
    (S : Finset (PrimePlace K)) :
    let b := testAt (T:=T) S p
    Nat.card A ^ Fintype.card (Other b) * Nat.card (OtherH A r b) =
      (∏ v : Other b, Nat.card (A.loc r v.val).Z1) * archProduct A r := by
  let b := testAt (T:=T) S p
  have h (v : Other b) :
      Nat.card A * Nat.card ((A.loc r v.val).H 2) =
      Nat.card (A.loc r v.val).Z1 * weight A r v.val.val := by
    rcases v with ⟨⟨w|w,hw⟩,hv⟩
    · rw [show weight A r (Place.finite w) = 1 from rfl,mul_one]
      exact finite_factor w (A.loc r (.finite w)) hk (fun e => hv (Or.inl e))
    · exact arch_factor w (A.loc r (.infinite w))
  dsimp only
  rw [weight_product A r S p,show Nat.card (OtherH A r b) =
    ∏ v : Other b, Nat.card ((A.loc r v.val).H 2) from Nat.card_pi]
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ] using
    Finset.prod_congr (s₁:=Finset.univ) rfl (fun v _ => h v)

#print axioms place_product

end Harbater.Relations
