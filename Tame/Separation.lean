module
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

@[expose] public section

/-!
Separating coordinates in the presence of the full diagonal. The proof
uses perfectness on successive sets of coordinates. This avoids classifying
all subdirect products of copies of a simple group.
-/

namespace Tame.Separation
open Equiv
open scoped commutatorElement

variable {I G : Type*} [Group G] (H : Subgroup (I → G))

def atPoint (i : I) (S : Finset I) : Subgroup G where
  carrier := {a | ∃ x ∈ H, x i = a ∧ ∀ j ∈ S, x j = 1}
  one_mem' := ⟨1,H.one_mem,rfl,fun _ _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,rfl,ex⟩ ⟨y,hy,rfl,ey⟩
    exact ⟨x*y,H.mul_mem hx hy,rfl,fun j hj => by simp [ex j hj,ey j hj]⟩
  inv_mem' := by
    rintro _ ⟨x,hx,rfl,ex⟩
    exact ⟨x⁻¹,H.inv_mem hx,rfl,fun j hj => by simp [ex j hj]⟩

def Diagonal : Prop := ∀ a, (fun _ => a) ∈ H
def Separates : Prop := ∀ i j : I, i ≠ j → ∃ x ∈ H, x i ≠ x j

theorem normal (h : Diagonal H) (i : I) (S : Finset I) :
    (atPoint H i S).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl,he⟩ a
  let u := fun _ : I => a
  exact ⟨u*x*u⁻¹, H.mul_mem (H.mul_mem (h a) hx) (H.inv_mem (h a)), rfl,
    fun j hj => by simp [he j hj]⟩

theorem nontrivial (hd : Diagonal H) (hs : Separates H) {i j : I} (hij : i ≠ j) :
    Nontrivial (atPoint H i {j}) := by
  obtain ⟨x,hx,he⟩ := hs i j hij
  have hm : x i * (x j)⁻¹ ∈ atPoint H i {j} := by
    refine ⟨x * (fun _ => x j)⁻¹, H.mul_mem hx (H.inv_mem (hd _)), rfl, ?_⟩
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst k
    exact mul_inv_cancel _
  exact ⟨⟨⟨_,hm⟩,1, fun h => he (mul_inv_eq_one.mp (congrArg Subtype.val h))⟩⟩

theorem union [DecidableEq I] (i : I) (S T : Finset I) :
    ⁅atPoint H i S,atPoint H i T⁆ ≤ atPoint H i (S ∪ T) := by
  apply Subgroup.commutator_le.mpr
  rintro _ ⟨x,hx,rfl,ex⟩ _ ⟨y,hy,rfl,ey⟩
  refine ⟨⁅x,y⁆, ?_, rfl, ?_⟩
  · rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)
  · intro j hj
    rcases Finset.mem_union.mp hj with h | h
    · simp [commutatorElement_def, ex j h]
    · simp [commutatorElement_def, ey j h]

theorem perfect [DecidableEq I] (D : Subgroup G) (hp : ⁅D,D⁆ = D)
    (hd : Diagonal H) (h : ∀ i j : I, i ≠ j → D ≤ atPoint H i {j})
    (i : I) (S : Finset I) (hi : i ∉ S) : D ≤ atPoint H i S := by
  induction S using Finset.induction_on with
  | empty => exact fun a _ => ⟨fun _ => a,hd a,rfl,by simp⟩
  | @insert j S hj ih =>
    rw [Finset.mem_insert, not_or] at hi
    have hu := union H i {j} S
    rw [Finset.singleton_union] at hu
    exact hp ▸ (Subgroup.commutator_mono (h i j hi.1) (ih hi.2)).trans hu

theorem full_of_perfect [Finite I] (D : Subgroup G) (hp : ⁅D,D⁆ = D)
    (hd : Diagonal H) (h : ∀ i j : I, i ≠ j → D ≤ atPoint H i {j})
    (x : I → G) (hx : ∀ i, x i ∈ D) : x ∈ H := by
  classical
  let := Fintype.ofFinite I
  have one (i : I) : (fun k => if k = i then x i else 1) ∈ H := by
    obtain ⟨u,hu,he,hzero⟩ := perfect H D hp hd h i (Finset.univ.erase i)
      (Finset.notMem_erase _ _) (hx i)
    have eq : u = fun k => if k = i then x i else 1 := by
      funext k
      by_cases hk : k = i
      · subst k
        simpa using he
      · rw [ite_eq_right hk]
        exact hzero k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
    exact eq ▸ hu
  have many (S : Finset I) : (fun i => if i ∈ S then x i else 1) ∈ H := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.notMem_empty, ite_false] using hd 1
    | @insert i S hi ih =>
      refine (show (fun k => if k ∈ insert i S then x k else 1) =
        (fun k => if k = i then x i else 1) * (fun k => if k ∈ S then x k else 1)
          from ?_) ▸ ?_
      · funext k
        by_cases hk : k = i <;> simp [hk,hi]
      · exact H.mul_mem (one i) ih
  simpa using many Finset.univ

theorem alternating [Finite I] {Z : Type*} [Fintype Z] [DecidableEq Z]
    (H : Subgroup (I → Perm Z)) (hn : 5 ≤ Nat.card Z)
    (hd : Diagonal H) (hs : Separates H) (x : I → Perm Z)
    (hx : ∀ i, x i ∈ alternatingGroup Z) : x ∈ H := by
  apply full_of_perfect H (alternatingGroup Z)
    (commutator_alternatingGroup_eq_self hn) hd _ x hx
  intro i j h
  have := normal H hd i {j}
  exact Equiv.Perm.alternatingGroup_le_of_normal hn (nontrivial H hd hs h)

end Tame.Separation
