module
public import Tame.Crown
public import Mathlib.Algebra.Group.IsCommutative

@[expose] public section

/-! The split abelian case, with the actual equivariant endomorphisms as coefficients. -/

namespace Tame.crown
open Function
open scoped IsMulCommutative

variable {B : Type*} [Group B] {A : Subgroup B} [A.Normal] {r : ℕ}

def Splits (σ : B ⧸ A →* B) : Prop :=
  ∀ y : B ⧸ A, QuotientGroup.mk' A (σ y) = y

def anchor (σ : B ⧸ A →* B) (j : Fin r) : crown A r →* B :=
  σ.comp ((QuotientGroup.mk' A).comp (coord j))

theorem anchor_compatible {σ : B ⧸ A →* B} (hs : Splits σ) (j : Fin r) :
    Compatible (anchor σ j) :=
  fun x i => (coord_compatible j x i).trans (hs _).symm

theorem anchor_base (σ : B ⧸ A →* B) (j : Fin r) (x : Fin r → A) :
    anchor σ j (base x) = 1 := by
  change σ (((x j) : B) : B ⧸ A) = 1
  rw [(QuotientGroup.eq_one_iff _).mpr (x j).property, map_one]

theorem column_base {σ : B ⧸ A →* B} (hs : Splits σ) (j : Fin r)
    (x : Fin r → A) (i : Fin r) :
    (column (anchor_compatible hs j) i).val (base x) = x i := by
  apply Subtype.ext
  change (x i : B) * (anchor σ j (base x))⁻¹ = (x i : B)
  rw [anchor_base, inv_one, mul_one]

abbrev scalars (σ : B ⧸ A →* B) :=
  { f : A →* A // ∀ (g : B ⧸ A) (a : A),
        f (MulAut.conjNormal (σ g) a) = MulAut.conjNormal (σ g) (f a) }

instance [Finite B] (σ : B ⧸ A →* B) : Finite (scalars σ) := by
  apply Finite.of_injective (fun t : scalars σ => (t.val : A → A))
  exact fun _ _ h => Subtype.ext (DFunLike.coe_injective h)

instance (σ : B ⧸ A →* B) : Nonempty (scalars σ) :=
  ⟨MonoidHom.id A, fun _ _ => rfl⟩

variable [IsMulCommutative A] {σ : B ⧸ A →* B}

def linearColumn (hs : Splits σ) (j : Fin r) (t : Fin r → scalars σ) :
    Z1 (action (anchor σ j)) := by
  let c := column (anchor_compatible hs j)
  refine ⟨fun x => ∏ i, (t i).val ((c i).val x), fun x y => ?_⟩
  rw [map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [(c i).property, map_mul]
  exact congrArg ((t i).val ((c i).val x) * ·)
    ((t i).property (QuotientGroup.mk' A (coord j x)) ((c i).val y))

theorem linearColumn_test (hs : Splits σ) (j : Fin r) (t : Fin r → scalars σ)
    (k : Fin r) (a : A) :
    (linearColumn hs j t).val (base fun i => if i = k then a else 1) = (t k).val a := by
  change (∏ i, (t i).val ((column (anchor_compatible hs j) i).val
    (base fun l => if l = k then a else 1))) = _
  rw [Finset.prod_eq_single k]
  · rw [column_base hs j _ k, ite_eq_left rfl]
  · intro i _ hi
    rw [column_base hs j _ i, ite_eq_right hi, map_one]
  · simp

theorem linearColumn_injective (hs : Splits σ) (j : Fin r) :
    Injective (linearColumn hs j) := by
  intro t u h
  funext k
  apply Subtype.ext
  apply MonoidHom.ext
  intro a
  rw [← linearColumn_test hs j t, ← linearColumn_test hs j u, h]

theorem many_linearColumns [Finite B] (hs : Splits σ) (j : Fin r) :
    Nat.card (scalars σ) ^ r ≤ Nat.card (Z1 (action (anchor σ j))) := by
  simpa only [Nat.card_fun, Nat.card_fin] using
    Nat.card_le_card_of_injective _ (linearColumn_injective hs j)

end Tame.crown
