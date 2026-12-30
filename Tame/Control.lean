module
public import Tame.Separation

@[expose] public section

/-! The controlled permutation in the prefix argument. -/

namespace Tame.Separation
open Equiv
open Equiv.Perm

variable {P Q Z S D R W : Type*}

def pull (k : P → Q) : (Q → Perm Z) →* (P → Perm Z) where
  toFun f := f ∘ k
  map_mul' _ _ := rfl
  map_one' := rfl

theorem transfer [Finite P] [Fintype Z] [DecidableEq Z]
    (H : Subgroup (P → Perm Z)) (hn : 5 ≤ Nat.card Z) (hd : Diagonal H)
    (x : P → Perm Z) (hx : ∀ i, x i ∈ alternatingGroup Z)
    (h : ∀ i j, (∀ f ∈ H, f i = f j) → x i = x j) : x ∈ H := by
  classical
  let k : P → H → Perm Z := fun i f => f.val i
  let I := Set.range k
  let π : P → I := Set.rangeFactorization k
  have hπ : Function.Surjective π := Set.rangeFactorization_surjective
  let s := Function.surjInv hπ
  have hs (i : I) : π (s i) = i := Function.surjInv_eq hπ i
  have hs' (i : P) (f : H) : f.val (s (π i)) = f.val i :=
    congrArg (fun v : I => v.val f) (hs _)
  let K := H.comap (pull π)
  have hdiag : Diagonal K := fun a => hd a
  have hsep : Separates K := by
    intro i j he
    obtain ⟨f,hf⟩ := Function.ne_iff.mp (show i.val ≠ j.val from fun h => he (Subtype.ext h))
    let y : I → Perm Z := fun t => t.val f
    exact ⟨y,show pull π y ∈ H from f.property,hf⟩
  have hm := alternating K hn hdiag hsep (x ∘ s) (fun i => hx _)
  have he : pull π (x ∘ s) = x := funext fun i => h _ _ (fun f hf => hs' i ⟨f,hf⟩)
  exact he ▸ (show pull π (x ∘ s) ∈ H from hm)

theorem separate_control [Nontrivial (Perm Z)]
    (H : Subgroup (P → Perm Z)) (d : P → D) (hd : ∀ f : D → Perm Z, f ∘ d ∈ H)
    {i j : P} (h : ∀ u ∈ H, u i = u j) : d i = d j := by
  classical
  obtain ⟨a,ha⟩ := exists_ne (1 : Perm Z)
  let f : D → Perm Z := fun y => if y = d i then a else 1
  by_contra he
  exact ha (by simpa [f,Ne.symm he] using h _ (hd f))

theorem controlled [Finite P] [Fintype Z] [DecidableEq Z] [Nontrivial (Perm Z)]
    (H : Subgroup (P → Perm Z)) (hn : 5 ≤ Nat.card Z)
    (d : P → D) (r : P → R) (w : P → W) (s : P → S)
    (hd : ∀ f : D → Perm Z, f ∘ d ∈ H) (hw : ∀ f : W → Perm Z, f ∘ w ∈ H)
    (π : R ↪ Perm Z) (hπ : π ∘ r ∈ H)
    (hs : ∀ i j, d i = d j → r i = r j → w i = w j → s i = s j)
    (v : S → Perm Z) (hv : ∀ a, v a ∈ alternatingGroup Z) :
    v ∘ s ∈ H := by
  apply transfer H hn (fun a => hd (fun _ => a)) _ (fun _ => hv _)
  intro i j he
  exact congrArg v (hs i j (separate_control H d hd he) (π.injective (he _ hπ))
    (separate_control H w hw he))

theorem even_repeat [Fintype Z] [Fintype S] [DecidableEq Z] [DecidableEq S]
    (he : Even (Nat.card Z)) (v : Perm S) :
    prodCongrLeft (fun _ : Z => v) ∈ alternatingGroup (S × Z) := by
  rw [mem_alternatingGroup, sign_prodCongrLeft, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  obtain ⟨n,hn⟩ := he
  rw [hn, ← two_mul, pow_mul, Int.units_sq, one_pow]

end Tame.Separation
