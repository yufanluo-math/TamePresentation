module
public import Harbater.PlaceData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.API

@[expose] public noncomputable section
namespace Harbater
open Tame Real NumberField
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open IsDedekindDomain MulAction BSD.Common.Herbrand
open scoped Pointwise
attribute [local instance] Ideal.Quotient.field
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] {N : ℕ}

lemma relative_cyclic (ht : TameOver F E N) (w : PrimePlace E) :
    IsCyclic (w.asIdeal.inertia Gal(E/F)) ∧ (w.asIdeal ^ 2).inertia Gal(E/F) = ⊥ := by
  let v := HeightOneSpectrum.under (𝓞 F) w
  have hv : w.asIdeal.LiesOver v.asIdeal := Ideal.over_under _
  have : Finite (𝓞 E ⧸ w.asIdeal) :=
    w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  refine Tangent.cyclic w ?_ ?_
  · intro g hg
    suffices (g : E →+* E) = RingHom.id E by
      ext x
      exact congrArg (fun f : E →+* E => f x) this
    exact IsFractionRing.ringHom_ext (A := 𝓞 E) (fun x => congrArg ((↑) : 𝓞 E → E) (hg x))
  · rw [inertia_card v w]
    intro hm
    have hh := (Ideal.mem_of_liesOver w.asIdeal v.asIdeal
      ((w.asIdeal.ramificationIdx (𝓞 F) : ℕ) : 𝓞 F)).mpr (by rw [map_natCast]; exact hm)
    exact (ht v w hv).1 (by simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hh)

lemma decomp_of_cyclic (w : PrimePlace E) (h : IsCyclic (w.asIdeal.inertia Gal(E/F))) :
    Group.rank (stabilizer Gal(E/F) w.asIdeal) ≤ 2 := by
  let v := HeightOneSpectrum.under (𝓞 F) w
  have hv : w.asIdeal.LiesOver v.asIdeal := Ideal.over_under _
  have : Finite (𝓞 E ⧸ w.asIdeal) :=
    w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  have : Finite (𝓞 F ⧸ v.asIdeal) :=
    v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  apply rank_two (Ideal.Quotient.stabilizerHom w.asIdeal v.asIdeal Gal(E/F))
  rw [Ideal.Quotient.ker_stabilizerHom]
  let f : w.asIdeal.inertia (stabilizer Gal(E/F) w.asIdeal) →* w.asIdeal.inertia Gal(E/F) :=
    { toFun := fun g => ⟨g.val.val, g.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact isCyclic_of_injective f (fun _ _ he => Subtype.ext (Subtype.ext
    (congrArg (fun z : w.asIdeal.inertia Gal(E/F) => z.val) he)))

lemma rank_over_map {G A B : Type} [Group G] [Group A] [Group B]
    [Finite G] [Finite A] [Finite B] (f : G →* B) (l : A →* G) (h : f.ker ≤ l.range) :
    Group.rank G ≤ Nat.card f.range + Group.rank A := by
  classical
  let := Fintype.ofFinite f.range
  obtain ⟨s,hs,hs'⟩ := Group.rank_spec A
  choose v hv using f.rangeRestrict_surjective
  let S := Finset.univ.image v ∪ s.image l
  let H := Subgroup.closure (S : Set G)
  have hl : l.range ≤ H := by
    have i : Subgroup.closure (s : Set A) ≤ H.comap l := by
      rw [Subgroup.closure_le]
      intro x hx
      exact Subgroup.subset_closure (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem l hx)) :
        l x ∈ S)
    rw [hs'] at i
    rintro _ ⟨x,rfl⟩
    exact i (show x ∈ ⊤ from trivial)
  have e : H = ⊤ := by
    apply top_unique
    intro x _
    let y := v (f.rangeRestrict x)
    have a : x / y ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_div,div_eq_one]
      exact (congrArg Subtype.val (hv (f.rangeRestrict x))).symm
    have b : y ∈ H := Subgroup.subset_closure (Finset.mem_union.mpr
      (.inl (Finset.mem_image_of_mem v (Finset.mem_univ _))) : y ∈ S)
    simpa using H.mul_mem (hl (h a)) b
  refine (Group.rank_le (S := S) e).trans ((Finset.card_union_le ..).trans ?_)
  rw [← hs,Nat.card_eq_fintype_card,← Finset.card_univ]
  exact Nat.add_le_add Finset.card_image_le Finset.card_image_le

#print axioms relative_cyclic
#print axioms rank_over_map

variable [IsGalois ℚ F] [IsGalois ℚ E] [Places F] [Places E]

/-- Regard a rational automorphism trivial on F as a relative one. -/
def relative (g : Gal(E/ℚ)) (e : g.restrictNormal F = 1) : Gal(E/F) :=
  { g.toRingEquiv with
    commutes' := fun x => by
      change g (algebraMap F E x) = algebraMap F E x
      rw [← AlgEquiv.restrictNormal_commutes g F x,e,AlgEquiv.one_apply] }

omit [IsGalois ℚ E] [Places F] in
lemma decomp_over (ht : TameOver F E N) (w : FPlace E) :
    Group.rank (w.decompOver ℚ) ≤ Nat.card Gal(F/ℚ) + 2 := by
  let f : w.decompOver ℚ →* Gal(F/ℚ) :=
    (AlgEquiv.restrictNormalHom F).comp (w.decompOver ℚ).subtype
  let l : w.decompOver F →* w.decompOver ℚ :=
    { toFun g := ⟨g.val.restrictScalars ℚ,g.prop⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hl : f.ker ≤ l.range := by
    intro g hg
    let b := relative g.val (F := F) (MonoidHom.mem_ker.mp hg)
    exact ⟨⟨b,g.prop⟩,rfl⟩
  exact (rank_over_map f l hl).trans (Nat.add_le_add (Nat.card_le_card_of_injective _
    (Subtype.val_injective (p:= (· ∈ f.range)))) (decomp_of_cyclic w.toPrime
      (relative_cyclic ht w.toPrime).1))

#print axioms decomp_over

lemma upper_vanish (ht : TameOver F E N) (w : FPlace E)
    (r : ℝ) (hr : 0 < r) (hb : (w.below F).upper ℚ r = ⊥) :
    w.upper ℚ r = ⊥ := by
  apply bot_unique
  intro g hg
  have e : g.restrictNormal F = 1 := by
    have he : g.restrictNormal F ∈ (w.below F).upper ℚ r := by
      rw [← FPlace.map_upper ℚ F w r]
      exact ⟨g,hg,rfl⟩
    rwa [hb,Subgroup.mem_bot] at he
  have h1 : g ∈ w.lower ℚ 1 := w.antitone_lower ℚ (Nat.one_le_iff_ne_zero.mpr
    (fun q => hr.not_ge ((psi_eq_zero _).mp q))) hg
  let l := relative g e
  have h2 : l ∈ (w.toPrime.asIdeal^2).inertia Gal(E/F) := h1
  rw [(relative_cyclic ht w.toPrime).2,Subgroup.mem_bot] at h2
  exact Subgroup.mem_bot.mpr (congrArg (fun σ : Gal(E/F) => σ.restrictScalars ℚ) h2)

omit [IsGalois ℚ E] in
lemma tame_inertia_base (ht : TameOver F E N) (w : FPlace E)
    (hb : (w.below F).inertiaOver ℚ = ⊥) : IsCyclic (w.inertiaOver ℚ) := by
  have : IsCyclic (w.inertiaOver F) := (relative_cyclic ht w.toPrime).1
  let l : w.inertiaOver F →* w.inertiaOver ℚ :=
    { toFun g := ⟨g.val.restrictScalars ℚ,g.prop⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  apply isCyclic_of_surjective l
  intro g
  have h : g.val.restrictNormal F ∈ (w.below F).inertiaOver ℚ := by
    rw [FPlace.inertiaOver,FPlace.asIdeal_below]
    exact restrict_inertia w.toPrime g.prop
  rw [hb,Subgroup.mem_bot] at h
  exact ⟨⟨relative g.val h,g.prop⟩,rfl⟩

#print axioms upper_vanish
#print axioms tame_inertia_base

omit [IsGalois ℚ E] in
lemma unramified_base (ht : TameOver F E N) (w : FPlace E)
    (hb : (w.below F).inertiaOver ℚ = ⊥) (hN : ¬w.p.val ∣ N) :
    w.inertiaOver ℚ = ⊥ := by
  apply bot_unique
  intro g hg
  have h : g.restrictNormal F ∈ (w.below F).inertiaOver ℚ := by
    rw [FPlace.inertiaOver,FPlace.asIdeal_below]
    exact restrict_inertia w.toPrime hg
  rw [hb,Subgroup.mem_bot] at h
  have z : InertiaTest N w.toPrime (relative g h) := by
    refine ⟨hg,.inl ?_⟩
    rw [mem_prime_iff,prime_eq]
    exact hN
  exact Subgroup.mem_bot.mpr (congrArg (fun σ : Gal(E/F) => σ.restrictScalars ℚ)
    (kill_inertia ht z))

#print axioms unramified_base

end Harbater
