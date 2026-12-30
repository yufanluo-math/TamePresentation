module
public import Harbater.NormalizeDescend
public import Harbater.LocalKernel
public import Harbater.AwayWild
public import Harbater.RestrictionCount
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTCard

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
set_option maxHeartbeats 3100000
variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset (PrimePlace K)} {T : Finset Nat.Primes} {p : Nat.Primes}

/-- The places whose local H² coordinates vanish on inflations. In
addition to all p-adic places we include the finite places artificially
introduced by enlarging the support to a set of rational primes. -/
def testAt (S : Finset (PrimePlace K)) (p : Nat.Primes) (v : SPlace K T) : Prop :=
  match v.val with
  | .finite w => w.p = p ∨ w.toPrime ∉ S
  | .infinite _ => False

abbrev Test (S : Finset (PrimePlace K)) (T : Finset Nat.Primes) (p : Nat.Primes) :=
  {v : SPlace K T // testAt S p v}

def localSub (S : Finset (PrimePlace K)) (v : Place K) : Subgroup (GalAbs v.Completion) :=
  match v with
  | .finite w => remove S w
  | .infinite _ => ⊥

abbrev localMap (v : Test S T p) := GalS.loc T (Ref.canon K) v.val.val
abbrev part (v : Test S T p) : Subgroup (GalAbs v.val.val.Completion) :=
  localSub S v.val.val

variable {M : CRep ℤ (Gtame K S)} [Finite M] [DiscreteTopology M]

lemma test_locals (h : carrier S ⊆ T) (hk : KilledBy p.val M) (v : Test S T p) :
    Nonempty (LocalSolutions M ((restrictTame h).comp (localMap v)) (part v)) := by
  rcases v with ⟨⟨w | w, hw⟩, h'⟩
  · change w.p = p ∨ w.toPrime ∉ S at h'
    apply solve_local (degree_frobSection w.Completion) _ _ _ hk
    · rw [ker_localDegreeMap]
      change wild p _ ≤ remove S w
      unfold remove
      split
      · rename_i ht
        rw [h'.resolve_right (not_not.mpr ht)]
      · exact wild_le (isClosed_localInertia _)
    · rw [ker_localDegreeMap]
      exact remove_le S w
    · intro x hx
      exact removed h w (Subgroup.mem_map_of_mem _ hx)
  · exact False.elim h'

omit [Finite M] in
lemma test_detect (h : carrier S ⊆ T) (hk : KilledBy p.val M)
    (a : GalS K T → M) (ca : Continuous a) (ha : Relative (restrictTame h) M a)
    (loc : ∀ v : Test S T p, (part v).map (localMap v).toMonoidHom ≤ silent a) :
    (restrictTame h).ker ≤ silent a := by
  apply inertia_generates h (silent_closed ca)
  intro w hw
  by_cases test : w.p = p ∨ w.toPrime ∉ S
  · exact loc ⟨SPlace.finite w hw,test⟩
  · have hs : w.toPrime ∈ S := by by_contra hn; exact test (.inr hn)
    have kill := removed h w
    rw [remove,ite_eq_left hs] at kill ⊢
    exact wild_silent (fun h' => test (.inl h')) hk ca ha kill

lemma test_vanishes (h : carrier S ⊆ T) (hk : KilledBy p.val M)
    (v : Test S T p) (x : M.H 2) :
    (M.res (restrictTame h)).locAtH (.canon K) v.val.val 2 (M.restH (restrictTame h) 2 x) = 0 := by
  obtain ⟨z,rfl⟩ := Two.choose_rep x
  obtain ⟨s⟩ := test_locals h hk v
  change (M.res _).restH (localMap v) 2 _ = _
  rw [← z.pull_cl,← Two.pull_cl,Two.zero_iff]
  refine ⟨s.a z,s.continuous z,fun g g' => ?_⟩
  rw [Two.pull_val,Two.pull_val]
  exact s.primitive z g g'

#print axioms test_locals
#print axioms test_detect
#print axioms test_vanishes

end Harbater.Relations
