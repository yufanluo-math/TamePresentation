module
public import Tame.FactorAction

@[expose] public section

/-! The outer permutation labels form a soluble quotient of a point stabilizer. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

lemma LogBound.quotient [Finite G] {J : Type u} [Group J] (f : G →* J)
    (hf : Surjective f) {c : ℝ} (h : LogBound G c) : LogBound J c := by
  intro A _ _ r
  have : Nonempty (Z1 r) := ⟨⟨fun _ => 1,fun _ _ => by simp⟩⟩
  have p : 0 < (Nat.card (Z1 r) : ℝ) := by
    have := Finite.of_surjective f hf
    exact Nat.cast_pos.mpr Nat.card_pos
  exact (Real.log_le_log p (Nat.cast_le.mpr (Z1.card_le_inflate r f hf))).trans
    (h A (r.comp f))

lemma solvable_image_of_subgroup (N : Subgroup G) [N.Normal] (U : Subgroup G)
    [Group.IsSolvable (G ⧸ N)] : Group.IsSolvable (U ⧸ N.subgroupOf U) := by
  let f := (QuotientGroup.mk' N).comp U.subtype
  have e : f.ker = N.subgroupOf U := by
    ext a
    rw [MonoidHom.mem_ker]
    exact QuotientGroup.eq_one_iff _
  let g := QuotientGroup.lift (N.subgroupOf U) f e.symm.le
  apply Group.isSolvable_of_isSolvable_injective (f := g)
  rw [← MonoidHom.ker_eq_bot_iff]
  apply g.ker.eq_bot_iff_forall.mpr
  intro x hx
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  exact (QuotientGroup.eq_one_iff _).mpr (e ▸ (show a ∈ f.ker from hx))

variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω}

namespace Factors
variable (d : Factors N t S)

abbrev image := d.phi.range
abbrev inside := (MulAut.conj : S →* MulAut S).range.subgroupOf d.image

noncomputable def identifyInside [IsSimpleGroup S] (h : ¬ IsMulCommutative S) :
    S ≃* d.inside :=
  (MulEquiv.ofBijective (MulAut.conj : S →* MulAut S).rangeRestrict
    ⟨fun _ _ e => simple_faithful h (congrArg Subtype.val e),
      MonoidHom.rangeRestrict_surjective _⟩).trans (subgroupOfEquivOfLe d.inner_le).symm

lemma inside_value [IsSimpleGroup S] (h : ¬ IsMulCommutative S) (a : S) :
    ((d.identifyInside h a : d.image) : MulAut S) = MulAut.conj a := rfl

lemma inside_pair [Finite S] [IsSimpleGroup S] (h : ¬ IsMulCommutative S)
    (p : SimplePair.{u}) : ∃ a b : d.inside, closure ({a,b} : Set d.inside) = ⊤ := by
  have : IsSimpleGroup d.inside := (d.identifyInside h).symm.isSimpleGroup
  exact p _

theorem outer_rank [Finite G] [Finite Ω] [Finite S] [IsSimpleGroup S] (s : Schreier.{u})
    {c : ℝ} (hc : 0 ≤ c) (h : LogBound G c) :
    (Group.rank (d.image ⧸ d.inside) : ℝ) ≤ 1 + c * Nat.card Ω := by
  let _ := Fintype.ofFinite S
  have := s S
  have := solvable_image_of_subgroup (MulAut.conj : S →* MulAut S).range d.image
  let f := (QuotientGroup.mk' d.inside).comp d.phi.rangeRestrict
  have hf : Surjective f := (QuotientGroup.mk'_surjective d.inside).comp
    (MonoidHom.rangeRestrict_surjective d.phi)
  exact rank_solvable (mul_nonneg hc (Nat.cast_nonneg _))
    ((t.subgroup_bound h).quotient f hf)

end Factors

end Tame.Lifting

