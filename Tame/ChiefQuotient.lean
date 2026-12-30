module
public import Tame.SimpleProduct
public import Tame.Induced

@[expose] public section

/-! A simple quotient and its stabilizer inside the ambient group. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

theorem simple_quotient [Finite G] [Nontrivial G] :
    ∃ M : Subgroup G, ∃ _ : M.Normal, IsSimpleGroup (G ⧸ M) := by
  have : Finite (Subgroup G) := Finite.of_injective (fun K : Subgroup G => (K : Set G))
    SetLike.coe_injective
  let D := {M : Subgroup G | M.Normal ∧ M ≠ ⊤}
  obtain ⟨M,⟨hM,hp⟩,hmax⟩ := (Set.toFinite D).exists_maximal ⟨⊥,inferInstance,bot_ne_top⟩
  have := QuotientGroup.nontrivial_iff.mpr hp
  refine ⟨M,hM,IsSimpleGroup.mk fun K hn => ?_⟩
  let f := QuotientGroup.mk' M
  have hi := comap_injective (QuotientGroup.mk'_surjective M)
  by_cases e : K.comap f = ⊤
  · exact Or.inr (hi (e.trans (comap_top f).symm))
  · have le := f.ker_le_comap K
    have hl : M ≤ K.comap f := (QuotientGroup.ker_mk' M).symm.le.trans le
    have el := le_antisymm (hmax (show K.comap f ∈ D from ⟨Normal.comap hn f,e⟩) hl) hl
    apply Or.inl
    apply hi
    rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
    exact el

variable (N : Subgroup G) [N.Normal] (M : Subgroup N)
open MulAction

abbrev actN : G →* MulAut N := MulAut.conjNormal

def guardSub : Subgroup G where
  carrier := {g | ∀ a : N, actN N g a ∈ M ↔ a ∈ M}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    intro a
    rw [map_mul,MulAut.mul_apply,hx,hy]
  inv_mem' {x} hx := by
    intro a
    rw [← hx (actN N x⁻¹ a),← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one]
    rfl

abbrev Positions := G ⧸ guardSub N M
abbrev origin : Positions N M := QuotientGroup.mk 1

lemma at_origin (g : G) : g • origin N M = (QuotientGroup.mk g : Positions N M) := by
  change (QuotientGroup.mk (g*1) : Positions N M) = _
  rw [mul_one]

lemma stab_origin (g : G) :
    g ∈ stabilizer G (origin N M) ↔ g ∈ guardSub N M := by
  rw [mem_stabilizer_iff,at_origin,eq_comm,QuotientGroup.eq]
  simp

variable [M.Normal]

lemma guard_contains : N ≤ guardSub N M := by
  intro g hg a
  have e : (⟨g,hg⟩ : N) ∈ normalizer (M : Set N) := by
    rw [normalizer_eq_top_iff.mpr inferInstance]
    exact mem_top _
  exact (mem_normalizer_iff.mp e a).symm

lemma acts_trivially (n : N) (i : Positions N M) : (n:G) • i = i := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective i
  change (QuotientGroup.mk ((n:G)*g) : Positions N M) = QuotientGroup.mk g
  rw [eq_comm,QuotientGroup.eq,← mul_assoc]
  apply guard_contains N M
  simpa using (show N.Normal from inferInstance).conj_mem (n:G) n.property g⁻¹

omit [M.Normal] in
lemma guard_preserves (g : G) (hg : g ∈ guardSub N M) :
    M.map (actN N g).toMonoidHom = M := by
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact (hg b).mpr hb
  · intro ha
    obtain ⟨b,rfl⟩ := (actN N g).surjective a
    exact ⟨b,(hg b).mp ha,rfl⟩

def onQuotient (g : guardSub N M) : MulAut (N ⧸ M) :=
  QuotientGroup.congr M M (actN N g) (guard_preserves N M _ g.property)

def onGuard : guardSub N M →* MulAut (N ⧸ M) where
  toFun := onQuotient N M
  map_one' := by
    apply DFunLike.ext
    intro a
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective a
    change (QuotientGroup.mk (actN N 1 a) : N ⧸ M) = QuotientGroup.mk a
    rw [map_one]
    rfl
  map_mul' g h := by
    apply DFunLike.ext
    intro a
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective a
    change (QuotientGroup.mk (actN N ((g:G)*h) a) : N ⧸ M) =
      QuotientGroup.mk (actN N g (actN N h a))
    rw [map_mul]
    rfl

lemma onGuard_mk (g : guardSub N M) (a : N) :
    onGuard N M g (QuotientGroup.mk' M a) = QuotientGroup.mk' M (actN N g a) := rfl

end Tame.Lifting
