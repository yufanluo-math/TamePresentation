module
public import Harbater.Supplement
public import Tame.RankInduction
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public noncomputable section
namespace Harbater.Relations
open Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Tame Tame.Lifting Function Subgroup
universe u
variable {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {N : Subgroup F} [N.Normal] {r : ℕ}

def Counts (N : Subgroup F) [N.Normal] (r : ℕ) : Prop :=
  ∀ (Q : Type u) [Group Q] [Finite Q] (f : F →* Q) (hf : Surjective f),
    IsOpen (f.ker : Set F) → ∀ (A : Subgroup Q) [A.Normal],
    IsChief A → A ≤ N.map f → IsMulCommutative A →
    (∀ n ∈ N.map f, ∀ a ∈ A, Commute n a) →
    letI := Subgroup.Normal.map (inferInstance : N.Normal) f hf
    Nat.card (Equivariant (N.map f) A) ≤ Nat.card A ^ r

lemma Normally.bot {J : Type*} [Group J] (r : ℕ) : Normally (⊥ : Subgroup J) r := by
  refine ⟨fun _ => 1,eq_bot_iff.mpr (normalClosure_le_normal ?_)⟩
  rintro _ ⟨i,rfl⟩
  exact one_mem _

open scoped IsMulCommutative in
lemma finite_normal (hr : 0 < r) (h : Counts N r) {Q : Type u} [Group Q] [Finite Q]
    (f : F →* Q) (hf : Surjective f) (ho : IsOpen (f.ker : Set F)) : Normally (N.map f) r := by
  by_contra hn
  let P (k : ℕ) := ∃ (J : Type u) (_ : Group J) (_ : Finite J) (p : F →* J),
    Nat.card J = k ∧ Surjective p ∧ IsOpen (p.ker : Set F) ∧ ¬ Normally (N.map p) r
  have hx : ∃ k, P k := ⟨_,Q,_,inferInstance,f,rfl,hf,ho,hn⟩
  obtain ⟨J,g,s,p,hk,hp,op,bad⟩ := Nat.find_spec hx
  have : (N.map p).Normal := Subgroup.Normal.map inferInstance _ hp
  have ne : N.map p ≠ ⊥ := fun e => bad (e.symm ▸ Normally.bot _)
  obtain ⟨A,an,ha,le⟩ := chief_below ne
  let π := QuotientGroup.mk' A
  have small : Normally ((N.map p).map π) r := by
    by_contra hb
    rw [map_map] at hb
    have po : IsOpen ((π.comp p).ker : Set F) := Subgroup.isOpen_mono (by
      intro x hx
      rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]) op
    exact Nat.find_min hx ((quotient_lt A ha.1).trans_eq hk)
      ⟨J ⧸ A,inferInstance,inferInstance,π.comp p,rfl,(QuotientGroup.mk'_surjective A).comp hp,po,hb⟩
  obtain ⟨x,hs⟩ := Normally.lifts le small
  have := abelian_of_supplements hr ha hs bad
  have comm (n : J) (hn : n ∈ N.map p) (a : J) (ha' : a ∈ A) : Commute n a := by
    let t (i : Fin r) := ((1 : A).val * (x i).val)
    have eq := hs (fun _ => 1)
    have hd := supplement_disjoint ha eq (fun e => bad ⟨t,e⟩)
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_sup_of_normal_right.mp (eq.ge hn)
    exact Commute.mul_left (show Commute b a from congrArg Subtype.val
      (mul_comm (⟨b,hb⟩ : A) ⟨a,ha'⟩)) (commute_of_normal_of_disjoint A _
        inferInstance inferInstance hd _ _ ha' hc).symm
  exact not_lt_of_ge (h J p hp op A ha le inferInstance comm) (too_many ha le hs bad)

#print axioms finite_normal

end Harbater.Relations
