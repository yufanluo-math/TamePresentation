module
public import Tame.RootLabels

@[expose] public section

/-! Independent changes of the free labels give distinct lifts with full projection. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

open MulAction
variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω} {x : Fin m → G}

namespace Factors
variable (d : Factors N t S)

variable [Finite Ω] (T : Tree x t)

open scoped Classical in
noncomputable def weights (b : Fin T.count → d.inside) (e : Arcs m Ω) : d.inside :=
  if h : e ∈ T.B then 1 else b (T.order.symm ⟨e,h⟩)

lemma weights_free (b : Fin T.count → d.inside) (k) :
    d.weights T b (T.order k).val = b k := by
  simp [weights,(T.order k).property]

variable [IsSimpleGroup S] (h : ¬ IsMulCommutative S)

noncomputable def adjust (b : Fin T.count → d.inside) (j : Fin m) : N :=
  d.split.symm fun i => (d.identifyInside h).symm (d.weights T b (j,i))

lemma adjusted_label (b : Fin T.count → d.inside) (e : Arcs m Ω) :
    d.tag (liftTuple N x (d.adjust T h b) e.1) e.2 =
      (d.weights T b e : d.image) * d.tag (x e.1) e.2 := by
  apply Subtype.ext
  change d.label ((d.adjust T h b e.1 : G) * x e.1) e.2 =
    ((d.weights T b e : d.image) : MulAut S) * d.label (x e.1) e.2
  rw [d.label_lift,adjust,MulEquiv.apply_symm_apply,← d.inside_value h,
    MulEquiv.apply_symm_apply]

lemma adjust_inj : Injective (d.adjust T h) := by
  intro b b' hb
  funext k
  have e := d.adjusted_label T h b (T.order k).val
  rw [hb,d.adjusted_label,d.weights_free,d.weights_free] at e
  exact Subtype.ext (mul_right_cancel e.symm)

abbrev Choices (x : Fin m → G) := {a : Fin m → N // d.Full (span (liftTuple N x a))}

noncomputable def extendLabel (b : GeneratesAbove d.inside (d.raw T)) : d.Choices x :=
  ⟨d.adjust T h b.val,by
    apply d.full_of_adjusted T _ _ _ b.property
    · intro k
      rw [d.adjusted_label,d.weights_free]; rfl
    · intro e he
      have e₁ := d.adjusted_label T h b.val e
      have e₂ : d.weights T b.val e = 1 := by simp [weights,he]
      have e₃ : d.tag (x e.1) e.2 = 1 := by
        apply Subtype.ext
        change d.phi _ = 1
        rw [T.flat e he,map_one]
      rw [e₂,e₃,coe_one,mul_one] at e₁
      exact congrArg Subtype.val e₁⟩

include h in
theorem many_choices [Finite S] [Finite G] (p : SimplePair.{u}) (s : Schreier.{u})
    {c : ℝ} (hc : 0 ≤ c) (hb : LogBound G c) (hx : span x ⊔ N = ⊤)
    (hm : c + 16 ≤ (m : ℝ)) :
    Nat.card S ^ (T.count - 2) ≤ Nat.card (d.Choices x) := by
  have : Nonempty Ω := ⟨t.pt⟩
  have ht := T.count_edges
  have hi := d.outer_rank s hc hb
  have ht' : (m:ℝ) * Nat.card Ω ≤ (T.count:ℝ) + Nat.card Ω := by exact_mod_cast ht.le
  have pos : (1:ℝ) ≤ Nat.card Ω := by exact_mod_cast Nat.card_pos (α := Ω)
  have large : Group.rank (d.image ⧸ d.inside) + 2 ≤ T.count := by
    have e := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (Nat.card Ω))
    have k : (Group.rank (d.image ⧸ d.inside) : ℝ) + 2 ≤ T.count := by linarith
    exact_mod_cast k
  have low := gaschutz_bound d.inside (d.raw T) (d.raw_generates T hx) (d.inside_pair h p) large
  rw [Nat.card_congr (d.identifyInside h).toEquiv]
  refine low.trans (Nat.card_le_card_of_injective (d.extendLabel T h) ?_)
  exact fun _ _ e => Subtype.ext (d.adjust_inj T h (congrArg Subtype.val e))

end Factors

end Tame.Lifting

