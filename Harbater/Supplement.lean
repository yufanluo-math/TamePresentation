module
public import Harbater.Projection

@[expose] public noncomputable section
namespace Harbater.Relations
open Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Tame Tame.Lifting Function Subgroup
variable {Q : Type*} [Group Q] {N A H : Subgroup Q} [N.Normal] [A.Normal] [H.Normal]
  {r : ℕ}

def Normally (N : Subgroup Q) (r : ℕ) : Prop :=
  ∃ x : Fin r → Q, normalClosure (Set.range x) = N

lemma chief_below [Finite Q] (h : N ≠ ⊥) : ∃ A : Subgroup Q, A.Normal ∧ IsChief A ∧ A ≤ N := by
  obtain ⟨A,⟨ha,ne,l⟩,m⟩ := exists_minimalFor_of_wellFoundedLT
    (fun X : Subgroup Q => X.Normal ∧ X ≠ ⊥ ∧ X ≤ N) (fun X => Nat.card X)
    ⟨N,inferInstance,h,le_rfl⟩
  refine ⟨A,ha,⟨ne,fun B hb b => ?_⟩,l⟩
  by_cases e : B = ⊥
  · exact Or.inl e
  exact Or.inr (Subgroup.eq_of_le_of_card_ge b (m ⟨hb,e,b.trans l⟩
    (Nat.card_le_card_of_injective (inclusion b) (inclusion_injective b))))

omit [N.Normal] in
lemma Normally.lifts (ha : A ≤ N) (h : Normally (N.map (QuotientGroup.mk' A)) r) :
    ∃ x : Fin r → N, ∀ a : Fin r → A,
      A ⊔ normalClosure (Set.range fun i => (a i).val * (x i).val) = N := by
  obtain ⟨y,hy⟩ := h
  let π := QuotientGroup.mk' A
  have ex (i : Fin r) : ∃ n : N, π n = y i := by
    have hi : y i ∈ N.map π := hy ▸ subset_normalClosure (Set.mem_range_self i)
    obtain ⟨b,hb,e⟩ := hi
    exact ⟨⟨b,hb⟩,e⟩
  choose x hx using ex
  refine ⟨x,fun a => ?_⟩
  let t (i : Fin r) := (a i).val * (x i).val
  have e : π ∘ t = y := by
    funext i
    change π ((a i).val * (x i).val) = _
    rw [map_mul,hx,show π (a i).val = 1 from (QuotientGroup.eq_one_iff _).mpr (a i).prop,one_mul]
  have he : (normalClosure (Set.range t)).map π = N.map π := by
    rw [map_normalClosure _ _ (QuotientGroup.mk'_surjective A),← Set.range_comp,e]
    exact hy
  have eq := congrArg (Subgroup.comap π) he
  rw [comap_map_eq,comap_map_eq,show π.ker = A from QuotientGroup.ker_mk' A,sup_eq_left.mpr ha,
    sup_comm] at eq
  exact eq

omit [N.Normal] in
lemma supplement_disjoint (ha : IsChief A) (h : A ⊔ H = N) (hne : H ≠ N) : Disjoint A H := by
  rcases ha.2 (A ⊓ H) inferInstance inf_le_left with e|e
  · exact disjoint_iff.mpr e
  exact (hne ((sup_eq_right.mpr (inf_eq_left.mp e)).symm.trans h)).elim

omit [N.Normal] in
lemma abelian_of_supplements {x : Fin r → N} (hr : 0 < r) (ha : IsChief A)
    (hs : ∀ a : Fin r → A,
      A ⊔ normalClosure (Set.range fun i => (a i).val * (x i).val) = N)
    (bad : ¬ Normally N r) : IsMulCommutative A := by
  let i : Fin r := ⟨0,hr⟩
  have c (a b : A) : Commute b.val (a.val * (x i).val) := by
    let y (j : Fin r) := a.val * (x j).val
    have hd := supplement_disjoint ha (hs (fun _ => a)) (fun e => bad ⟨y,e⟩)
    exact commute_of_normal_of_disjoint A _ inferInstance inferInstance hd _ _ b.prop
      (subset_normalClosure (Set.mem_range_self i))
  refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
  have h := c b a
  have k := c 1 a
  rw [coe_one,one_mul] at k
  change a.val * b.val = b.val * a.val
  apply mul_right_cancel (b := (x i).val)
  rw [mul_assoc,h.eq,mul_assoc,← k.eq,← mul_assoc]

#print axioms Normally.lifts
#print axioms abelian_of_supplements

lemma too_many [Finite Q] {x : Fin r → N} (ha : IsChief A) (hA : A ≤ N)
    (hs : ∀ a : Fin r → A,
      A ⊔ normalClosure (Set.range fun i => (a i).val * (x i).val) = N)
    (bad : ¬ Normally N r) :
    Nat.card A ^ r < Nat.card (Equivariant N A) := by
  have ex (a : Fin r → A) : ∃ f : Equivariant N A,
      (∀ b : A, f.val (inclusion hA b) = b) ∧ ∀ i, f.val (x i) = (a i)⁻¹ := by
    let y (i : Fin r) := (a i).val * (x i).val
    have hd := supplement_disjoint ha (hs a) (fun e => bad ⟨y,e⟩)
    obtain ⟨f,hf,hp⟩ := retract hA (hs a) hd
    refine ⟨f,hf,fun i => ?_⟩
    have z := hp ((inclusion hA (a i)) * x i) (subset_normalClosure (Set.mem_range_self i))
    rw [map_mul,hf] at z
    exact eq_inv_of_mul_eq_one_right z
  choose p hp hq using ex
  have hi : Injective p := by
    intro a b e
    funext i
    apply inv_injective
    rw [← hq a i,← hq b i,e]
  have hn (a) : p a ≠ emptyMap N A := by
    obtain ⟨b,hb⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ha.1
    intro h
    exact hb ((hp a b).symm.trans (by rw [h]; rfl))
  let j : Option (Fin r → A) → Equivariant N A := fun u => u.elim (emptyMap N A) p
  have hj : Injective j := by
    rintro (_|a) (_|b) h
    · rfl
    · exact (hn b h.symm).elim
    · exact (hn a h).elim
    · exact congrArg some (hi h)
  have hc := Nat.card_le_card_of_injective j hj
  have := Fintype.ofFinite A
  rw [show Nat.card (Option (Fin r → A)) = Nat.card A ^ r + 1 from by
    simp [Nat.card_eq_fintype_card]] at hc
  exact hc

#print axioms too_many

end Harbater.Relations
