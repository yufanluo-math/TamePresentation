module
public import Harbater.Squares
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Squarefree

@[expose] public noncomputable section
namespace Harbater
open Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

lemma product_twos {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]
    [Finite A] [Finite B] [Finite C] (e : A ≃* B × C) :
    Nat.card (twos B) * Nat.card (twos C) ≤ Nat.card (twos A) := by
  let f : twos B × twos C → twos A :=
    fun p => ⟨e.symm (p.1.val,p.2.val),by
      change e.symm _ ^ 2 = 1
      rw [← map_pow,Prod.pow_def,show p.1.val^2 = 1 from p.1.prop,
        show p.2.val^2 = 1 from p.2.prop,show ((1:B),(1:C)) = (1:B × C) from rfl,map_one]⟩
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  intro x y he
  have eq := e.symm.injective (congrArg Subtype.val he)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))

lemma two_signs {n : ℕ} (hn : 2 < n) : 2 ≤ Nat.card (twos (ZMod n)ˣ) := by
  have : NeZero n := ⟨by omega⟩
  let x : twos (ZMod n)ˣ := ⟨-1,by change (-1 : (ZMod n)ˣ)^2 = 1; simp⟩
  have he : x ≠ 1 := by
    intro h
    have g : (-1 : ZMod n) = 1 := congrArg (fun a : twos (ZMod n)ˣ => a.val.val) h
    rw [ZMod.neg_one_eq_one_iff] at g
    omega
  have : Nontrivial (twos (ZMod n)ˣ) := ⟨⟨x,1,he⟩⟩
  exact Finite.one_lt_card

def oddPrimes (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p ∧ 2 < p

lemma sign_count (s : Finset ℕ) (hs : oddPrimes s) :
    2^s.card ≤ Nat.card (twos (ZMod (∏ p ∈ s, p))ˣ) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,Finset.prod_empty,pow_zero]
    exact Nat.card_pos
  | @insert p s h ih =>
    have hp := hs p (Finset.mem_insert_self ..)
    have ht : oddPrimes s := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp.1 (ht q hq).1).mpr fun he => h (he.symm ▸ hq)
    have hq : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (ht q hq).1.pos
    have : NeZero p := ⟨hp.1.ne_zero⟩
    have : NeZero (∏ q ∈ s, q) := ⟨hq.ne'⟩
    rw [Finset.card_insert_of_notMem h,Finset.prod_insert h,pow_succ']
    exact (Nat.mul_le_mul (two_signs hp.2) (ih ht)).trans
      (product_twos ((Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans .prodUnits))

#print axioms sign_count

end Harbater
