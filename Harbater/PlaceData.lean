module
public import Harbater.Imaginary
public import Harbater.Orbits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-! Orbits of places and the interface to the nonabelian cocycle count. -/
@[expose] public section
noncomputable section
namespace Harbater
open Tame NumberField MulAction
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField Pointwise
set_option backward.isDefEq.respectTransparency false

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Places L]
   {S : Finset (PrimePlace ℚ)}

lemma place_small (h : Admissible ℚ S L) (w : Place L) :
    Group.rank (stabilizer Gal(L/ℚ) w) ≤ 2 := by
  cases w with
  | finite v =>
    have e : stabilizer Gal(L/ℚ) (Place.finite v) = v.decompOver ℚ := by
      ext g
      rw [mem_stabilizer_iff, Place.smul_finite, Place.finite.injEq, FPlace.mem_decompOver]
    rw [e]
    exact decomp_two h v.toPrime
  | infinite v =>
    let D := stabilizer Gal(L/ℚ) (Place.infinite v)
    have e (g : Gal(L/ℚ)) : g ∈ D ↔ g = 1 ∨ g = v.conjOver ℚ := by
      rw [show D = _ from rfl, mem_stabilizer_iff, Place.smul_infinite,
        Place.infinite.injEq, IPlace.smul_eq_iff]
    let t : D := ⟨v.conjOver ℚ,(e _).mpr (Or.inr rfl)⟩
    have : IsCyclic D := by
      refine ⟨t,fun g => ?_⟩
      rcases (e _).mp g.property with he|he
      · exact ⟨0,by change t ^ (0:ℤ) = g; rw [zpow_zero]; exact Subtype.ext he.symm⟩
      · exact ⟨1,by change t ^ (1:ℤ) = g; rw [zpow_one]; exact Subtype.ext he.symm⟩
    exact (rank_one (G:=D)).trans (by decide)

abbrev Fibre (L : Type) [Field L] [NumberField L] [Places L] (v : Place ℚ) :=
  {w : Place L // w.below ℚ = v}

instance fibreAct {v : Place ℚ} : MulAction Gal(L/ℚ) (Fibre L v) where
  smul g w := ⟨g • w.val,(w.val.below_smul g).trans w.property⟩
  one_smul w := Subtype.ext (one_smul Gal(L/ℚ) w.val)
  mul_smul g k w := Subtype.ext (mul_smul g k w.val)

omit [IsGalois ℚ L] in
lemma fibre_stab {v : Place ℚ} (w : Fibre L v) :
    stabilizer Gal(L/ℚ) w = stabilizer Gal(L/ℚ) w.val := by
  ext g
  exact ⟨fun a => congrArg Subtype.val (show g • w = w from a),fun b => Subtype.ext b⟩

def site {T : Finset Nat.Primes} : Option T → Place ℚ
  | none => .infinite ratInf
  | some p => .finite (ratPlace p.val)

abbrev Points (E : Level) (T : Finset Nat.Primes) (p : Option T) := Fibre E (site p)

variable (E : Level) (T : Finset Nat.Primes)

def tamePoints (h : Admissible ℚ S E) : PointData E.G (Points E T) (fun _ => 2) where
  base p := Classical.ofNonempty
  cover p w := by
    let u : Points E T p := Classical.ofNonempty
    obtain ⟨g,hg⟩ := Place.exists_smul_eq (u.property.trans w.property.symm)
    exact ⟨g,Subtype.ext hg⟩
  small p := by
    rw [fibre_stab]
    exact place_small h _

def atInfinity (w : IPlace E) : Points E T none :=
  ⟨.infinite w,congrArg Place.infinite (Subsingleton.elim ..)⟩

def atPrime (w : FPlace E) (hw : w.p ∈ T) : Points E T (some ⟨w.p,hw⟩) :=
  ⟨.finite w,congrArg Place.finite w.below_rat⟩

lemma atInfinity_surj : Function.Surjective (atInfinity E T) := by
  rintro ⟨w,hw⟩
  cases w with
  | finite w => cases hw
  | infinite w => exact ⟨w,rfl⟩

lemma atInfinity_smul (g : E.G) (w : IPlace E) :
    atInfinity E T (g • w) = g • atInfinity E T w := rfl

lemma atPrime_smul (g : E.G) (w : FPlace E) (hw : w.p ∈ T) :
    (g • atPrime E T w hw).val = .finite (g • w) := rfl

#print axioms tamePoints
end Harbater
