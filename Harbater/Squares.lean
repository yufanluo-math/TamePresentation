module
public import Harbater.Orbits
public import Mathlib.GroupTheory.Schreier

@[expose] public noncomputable section
namespace Harbater
open Tame Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Subgroup
variable {G H : Type*} [Group G] [CommGroup H] [Finite G] [Finite H]

def twos (H : Type*) [CommGroup H] := (powMonoidHom (α := H) 2).ker
def squares (H : Type*) [CommGroup H] := (powMonoidHom (α := H) 2).range

lemma square_count (H : Type*) [CommGroup H] [Finite H] :
    Nat.card (twos H) * Nat.card (squares H) = Nat.card H :=
  Subgroup.card_ker_mul_card_range _

lemma two_bound (H : Type*) [CommGroup H] [Finite H] :
    Nat.card (twos H) ≤ 2 ^ Group.rank H := by
  have h : Nat.card (twos H) = Nat.card (H ⧸ squares H) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (squares H)))
    rw [square_count]
    exact (squares H).index_mul_card.symm
  have he : ∀ g : H ⧸ squares H, g^2 = 1 := by
    intro g
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (squares H) g
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff (x ^ 2)).mpr
    exact ⟨x,rfl⟩
  have r := Group.rank_le_of_surjective _ (QuotientGroup.mk'_surjective (squares H))
  rw [h]
  exact (Nat.le_of_dvd (by positivity) (card_dvd_exponent_pow_rank' _ he)).trans
    (Nat.pow_le_pow_right (by decide) r)

lemma square_bound (f : G →* H) {b : ℕ} (hc : Nat.card H ≤ b * Nat.card f.range) :
    Nat.card (twos H) ≤ b * 2 ^ Group.rank G := by
  let t : squares f.range → squares H :=
    fun x => ⟨x.val.val,by
      obtain ⟨y,hy⟩ := x.prop
      exact ⟨y.val,congrArg Subtype.val hy⟩⟩
  have ht : Nat.card (squares f.range) ≤ Nat.card (squares H) :=
    Nat.card_le_card_of_injective t fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun q : squares H => q.val) e))
  have hu := (two_bound f.range).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Group.rank_range_le (f:=f)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := (squares H)))
  rw [square_count,mul_assoc]
  refine hc.trans (Nat.mul_le_mul_left _ ?_)
  rw [← square_count f.range]
  exact Nat.mul_le_mul hu ht

#print axioms square_bound

end Harbater
