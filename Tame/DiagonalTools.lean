module
public import Tame.SimpleProduct
public import Tame.Rows

@[expose] public section

/-! Comparing simple quotients, bounding automorphisms, and counting blocks. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

variable {S : Type u} [Group S]

theorem compare_quotients (f g : G →* S) (hf : Surjective f) (hg : Surjective g)
    (hk : f.ker = g.ker) : ∃ a : MulAut S, ∀ w : G, a (f w) = g w := by
  let x := QuotientGroup.quotientKerEquivOfSurjective f hf
  let y := QuotientGroup.quotientKerEquivOfSurjective g hg
  refine ⟨x.symm.trans ((QuotientGroup.quotientMulEquivOfEq hk).trans y),fun w => ?_⟩
  change y (QuotientGroup.quotientMulEquivOfEq hk (x.symm (x (QuotientGroup.mk w)))) = g w
  rw [MulEquiv.symm_apply_apply,QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

theorem count_aut (S : Type u) [Group S] [Finite S] [IsSimpleGroup S] (p : SimplePair.{u}) :
    Nat.card (MulAut S) ≤ Nat.card S ^ 2 := by
  obtain ⟨a,b,h⟩ := p S
  let f : MulAut S → S × S := fun z => (z a,z b)
  have inj : Injective f := by
    intro i j e
    apply MulEquiv.toMonoidHom_injective
    apply MonoidHom.eq_of_eqOn_dense h
    rintro _ (rfl|rfl)
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  simpa only [Nat.card_prod,sq] using Nat.card_le_card_of_injective f inj

variable {Ω : Type u} {R : Type u}

theorem half_image [Finite Ω] (f : Ω → R) (hn : ∀ i, ∃ j, j ≠ i ∧ f j = f i) :
    Nat.card (Set.range f) * 2 ≤ Nat.card Ω := by
  classical
  choose a ha using (fun i : Set.range f => i.property)
  choose b hb hb' using hn
  let g (i : Set.range f × Bool) : Ω := if i.2 then b (a i.1) else a i.1
  have hg (i : Set.range f × Bool) : f (g i) = i.1.val := by
    unfold g
    split
    · rw [hb',ha]
    · rw [ha]
  have inj : Injective g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    have eq : i = j := Subtype.ext ((hg (i,x)).symm.trans
      ((congrArg f e).trans (hg (j,y))))
    subst j
    cases x <;> cases y <;> simp [g,hb,Ne.symm (hb _)] at e ⊢
  have k := Nat.card_le_card_of_injective g inj
  rw [Nat.card_prod,show Nat.card Bool = 2 from by simp [Nat.card_eq_fintype_card]] at k
  exact k

theorem card_sets (Ω : Type u) [Finite Ω] : Nat.card (Set Ω) = 2 ^ Nat.card Ω := by
  classical
  let _ := Fintype.ofFinite Ω
  simp [Nat.card_eq_fintype_card]

end Tame.Lifting

