module
public import Tame.ChiefBound

@[expose] public noncomputable section
namespace Tame.Lifting
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

lemma image_pair {A : Type u} [Group A] {a b : A}
    (h : closure ({a,b} : Set A) = ⊤) (e : MulAut A) :
    closure ({e a,e b} : Set A) = ⊤ := by
  have k := e.toMonoidHom.map_closure ({a,b} : Set A)
  rw [h,Subgroup.map_top,MonoidHom.range_eq_top.mpr e.surjective,
    Set.image_insert_eq,Set.image_singleton] at k
  exact k.symm

lemma mob_pair {A : Type u} [Group A] {a b : A}
    (h : closure ({a,b} : Set A) = ⊤) {e e' : MulAut A}
    (h₁ : e a = e' a) (h₂ : e b = e' b) : e = e' := by
  apply MulEquiv.toMonoidHom_injective
  apply MonoidHom.eq_of_eqOn_dense h
  rintro _ (rfl|rfl)
  · exact h₁
  · exact h₂

/-- Vary both entries of the generating pair under automorphisms of the kernel. -/
theorem count_padded [Finite G] (N : Subgroup G) [N.Normal]
    (x : Fin (m+2) → G) (hx : span x ⊔ N = ⊤)
    (a b : N) (h : closure ({a,b} : Set N) = ⊤)
    (hr : Group.rank (G ⧸ N) ≤ m) :
    Nat.card (MulAut N) * Nat.card N ^ m ≤ Nat.card (GeneratesAbove N x) := by
  obtain ⟨y,hy⟩ := (projects_iff N).mp hr
  have e : span (pad 1 1 y) ⊔ N = ⊤ :=
    top_unique ((projects_sup N hy).symm.le.trans (sup_le_sup (span_pad y 1 1) le_rfl))
  rw [gaschutz N x (pad 1 1 y) hx e]
  let f : MulAut N × (Fin m → N) → GeneratesAbove N (pad 1 1 y) :=
    fun z => ⟨pad (z.1 a) (z.1 b) z.2,padded_lift N y hy _ _ (image_pair h z.1) z.2⟩
  have inj : Injective f := by
    rintro ⟨e,u⟩ ⟨e',v⟩ huv
    have eq := congrArg Subtype.val huv
    apply Prod.ext
    · apply mob_pair h
      · simpa only [f,pad,Fin.cons_zero] using congrFun eq 0
      · simpa only [f,pad,Fin.cons_succ,Fin.cons_zero] using congrFun eq (Fin.succ (0 : Fin (m+1)))
    · funext i
      simpa only [f,pad,Fin.cons_succ] using congrFun eq i.succ.succ
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective f inj

theorem count_labels [Finite G] (N : Subgroup G) [N.Normal]
    (x : Fin m → G) (hx : span x ⊔ N = ⊤)
    (pair : ∃ a b : N, closure ({a,b} : Set N) = ⊤)
    (hr : Group.rank (G ⧸ N) + 2 ≤ m)
    (h : Nat.card N ≤ Nat.card (MulAut N)) :
    Nat.card N ^ (m-1) ≤ Nat.card (GeneratesAbove N x) := by
  obtain ⟨a,b,hab⟩ := pair
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, m = k+2 := ⟨m-2, by omega⟩
  rw [show k+2-1 = k+1 by omega,pow_succ']
  exact (Nat.mul_le_mul_right _ h).trans (count_padded N x hx a b hab (by omega))

#print axioms count_labels

end Tame.Lifting
