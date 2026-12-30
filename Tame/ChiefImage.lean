module
public import Tame.SectionCocycle

@[expose] public section

/-! Centralizer reduction for a nonabelian chief factor. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

variable (N : Subgroup G) [N.Normal]

abbrev AdGroup := (MulAut.conjNormal (H := N)).range
abbrev ad : G →* AdGroup N := (MulAut.conjNormal (H := N)).rangeRestrict
abbrev inn : Subgroup (AdGroup N) := N.map (ad N)

lemma ad_onto : Surjective (ad N) := MonoidHom.rangeRestrict_surjective _

instance inn_normal : (inn N).Normal := Subgroup.Normal.map inferInstance _ (ad_onto N)

lemma ad_kernel : (ad N).ker ≤ centralizer (N : Set G) := by
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  rw [mem_centralizer_iff]
  intro a ha
  have e := DFunLike.congr_fun (congrArg Subtype.val hg) (⟨a,ha⟩ : N)
  have d : g*a*g⁻¹ = a := congrArg Subtype.val e
  exact (mul_inv_eq_iff_eq_mul.mp d).symm

lemma central_trivial {g : G} (h : g ∈ centralizer (N : Set G)) : ad N g = 1 := by
  apply Subtype.ext
  ext a
  change g * (a : G) * g⁻¹ = (a : G)
  rw [← mem_centralizer_iff.mp h a a.property, mul_inv_cancel_right]

lemma inn_faithful (hc : IsChief N) (ha : ¬ IsMulCommutative N) :
    Injective ((ad N).subgroupMap N) := by
  have d : N ⊓ (ad N).ker = ⊥ := by
    rcases hc.2 (N ⊓ (ad N).ker) inferInstance inf_le_left with h | h
    · exact h
    exact (ha (le_centralizer_iff_isMulCommutative.mp
      ((h.symm.le.trans inf_le_right).trans (ad_kernel N)))).elim
  intro x y e
  have v : ad N (x : G) = ad N (y : G) := congrArg Subtype.val e
  apply Subtype.ext
  apply mul_inv_eq_one.mp
  apply (N ⊓ (ad N).ker).eq_bot_iff_forall.mp d
  exact ⟨N.mul_mem x.property (N.inv_mem y.property),by
    change ad N ((x : G) * (y : G)⁻¹) = 1
    rw [map_mul,map_inv,v,mul_inv_cancel]⟩

noncomputable def identify (hc : IsChief N) (ha : ¬ IsMulCommutative N) : N ≃* inn N :=
  MulEquiv.ofBijective _ ⟨inn_faithful N hc ha,(ad N).subgroupMap_surjective N⟩

lemma inn_nonabelian (hc : IsChief N) (ha : ¬ IsMulCommutative N) :
    ¬ IsMulCommutative (inn N) := by
  intro h
  apply ha
  rw [← Subgroup.commutator_self_eq_bot_iff]
  have eq : (⁅N,N⁆).map (ad N) = ⊥ := by
    rw [Subgroup.map_commutator,Subgroup.commutator_self_eq_bot_iff]
    exact h
  rcases hc.2 _ inferInstance (commutator_le_inf N N |>.trans inf_le_left) with hh|hh
  · exact hh
  rw [hh] at eq
  have k : N ≤ (ad N).ker := by
    intro a h
    rw [MonoidHom.mem_ker]
    exact mem_bot.mp (eq ▸ (show ad N a ∈ N.map (ad N) from ⟨_,h,rfl⟩))
  exact (ha (le_centralizer_iff_isMulCommutative.mp (k.trans (ad_kernel N)))).elim

/-- Every nontrivial normal subgroup of the induced automorphism group
contains the image of the chief factor. -/
theorem monolith (hc : IsChief N) (A : Subgroup (AdGroup N)) [A.Normal]
    (h : A ≠ ⊥) : inn N ≤ A := by
  let K := A.comap (ad N)
  have : K.Normal := Normal.comap inferInstance _
  rcases hc.2 (K ⊓ N) inferInstance inf_le_right with e|e
  · have d := Subgroup.commutator_eq_bot_iff_le_centralizer.mp
      (bot_unique ((commutator_le_inf K N).trans_eq e))
    apply (h _).elim
    apply A.eq_bot_iff_forall.mpr
    intro a ha
    obtain ⟨g,rfl⟩ := ad_onto N a
    exact central_trivial N (d (show g ∈ K from ha))
  · exact map_le_iff_le_comap.mpr (e.symm.le.trans inf_le_left)

end Tame.Lifting
