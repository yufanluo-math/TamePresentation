module
public import Harbater.TameLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Relative

@[expose] public section
noncomputable section
namespace Harbater
open Tame NumberField IsDedekindDomain MulAction
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.Common.Herbrand
open scoped NumberField Pointwise
attribute [local instance] Ideal.Quotient.field
set_option backward.isDefEq.respectTransparency false

theorem rank_one {G : Type*} [Group G] [Finite G] [IsCyclic G] : Group.rank G ≤ 1 := by
  classical
  obtain ⟨a,ha⟩ := exists_zpow_surjective G
  have full : Subgroup.closure (↑({a} : Finset G) : Set G) = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨k,rfl⟩ := ha g
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) k
  simpa using Group.rank_le full

theorem rank_two {G H : Type*} [Group G] [Group H] [Finite G] [IsCyclic H]
    (f : G →* H) (hc : IsCyclic f.ker) : Group.rank G ≤ 2 := by
  classical
  obtain ⟨a,ha⟩ := exists_zpow_surjective f.ker
  obtain ⟨b,hb⟩ := exists_zpow_surjective f.range
  obtain ⟨y,hy⟩ := b.property
  let S : Finset G := {a.val, y}
  let D := Subgroup.closure (S : Set G)
  have full : D = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨k,hk⟩ := hb (f.rangeRestrict x)
    have hm : x / y^k ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_div, map_zpow, hy, div_eq_one]
      exact (congrArg Subtype.val hk).symm
    obtain ⟨l,hl⟩ := ha ⟨_,hm⟩
    have h : x / y^k ∈ D := by
      rw [← show a.val ^ l = x / y ^ k from congrArg Subtype.val hl]
      exact D.zpow_mem (Subgroup.subset_closure (by simp [S])) _
    simpa using D.mul_mem h (D.zpow_mem (show y ∈ D from Subgroup.subset_closure
      (by simp [S])) k)
  exact (Group.rank_le full).trans ((Finset.card_insert_le _ _).trans (by simp))

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {S : Finset (PrimePlace ℚ)}

theorem tame_character (h : Admissible ℚ S L) (w : PrimePlace L) :
    IsCyclic (w.asIdeal.inertia Gal(L/ℚ)) ∧ (w.asIdeal^2).inertia Gal(L/ℚ) = ⊥ := by
  let v := HeightOneSpectrum.under (𝓞 ℚ) w
  have hv : w.asIdeal.LiesOver v.asIdeal := Ideal.over_under _
  have : Finite (𝓞 L ⧸ w.asIdeal) :=
    w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  refine Tangent.cyclic w ?_ ?_
  · intro g hg
    suffices (g : L →+* L) = RingHom.id L by
      ext x
      exact congrArg (fun f : L →+* L => f x) this
    exact IsFractionRing.ringHom_ext (A := 𝓞 L) (fun x => congrArg ((↑) : 𝓞 L → L) (hg x))
  · rw [inertia_card v w]
    intro hm
    have hh := (Ideal.mem_of_liesOver w.asIdeal v.asIdeal
      ((w.asIdeal.ramificationIdx (𝓞 ℚ) : ℕ) : 𝓞 ℚ)).mpr (by rw [map_natCast]; exact hm)
    exact (h v w hv).2 (by simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hh)

theorem decomp_two (h : Admissible ℚ S L) (w : PrimePlace L) :
    Group.rank (stabilizer Gal(L/ℚ) w.asIdeal) ≤ 2 := by
  let v := HeightOneSpectrum.under (𝓞 ℚ) w
  have hv : w.asIdeal.LiesOver v.asIdeal := Ideal.over_under _
  have : Finite (𝓞 L ⧸ w.asIdeal) :=
    w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) :=
    v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  have := (tame_character h w).1
  apply rank_two (Ideal.Quotient.stabilizerHom w.asIdeal v.asIdeal Gal(L/ℚ))
  rw [Ideal.Quotient.ker_stabilizerHom]
  let f : w.asIdeal.inertia (stabilizer Gal(L/ℚ) w.asIdeal) →* w.asIdeal.inertia Gal(L/ℚ) :=
    { toFun := fun g => ⟨g.val.val, g.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact isCyclic_of_injective f (fun _ _ he => Subtype.ext (Subtype.ext
    (congrArg (fun z : w.asIdeal.inertia Gal(L/ℚ) => z.val) he)))

theorem no_wild [Places L] (h : Admissible ℚ S L) (w : FPlace L) {r : ℝ} (hr : 0 < r) :
    w.upper ℚ r = ⊥ := by
  have hz : w.lower ℚ 1 = ⊥ := (tame_character h w.toPrime).2
  apply bot_unique
  change w.lower ℚ (psi (w.lower ℚ) r) ≤ _
  rw [← hz]
  exact w.antitone_lower ℚ (Nat.one_le_iff_ne_zero.mpr
    (fun q => hr.not_ge ((psi_eq_zero _).mp q)))

#print axioms decomp_two
#print axioms no_wild

end Harbater
