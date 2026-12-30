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
/-- Omit one point in each fibre of a retraction. -/
abbrev Omitted {A B : Type*} (f : A → B) := {b : B // b ∉ Set.range f}

lemma omitted_card {A B : Type*} [Finite A] [Finite B] {f : A → B} (hf : Injective f) :
    Nat.card A + Nat.card (Omitted f) = Nat.card B := by
  have e := Equiv.ofInjective f hf
  rw [Nat.card_congr e,← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl (fun b => b ∈ Set.range f))

lemma diag_exponent {t b r : ℕ} (h : 4 ≤ m) (cover : b + r = t) (h' : b * 2 ≤ t) :
    2*r + m*b ≤ (m-1)*t := by
  have h₂ := Nat.mul_le_mul_left (m-2) h'
  rw [Nat.sub_mul,Nat.sub_mul] at h₂
  rw [Nat.sub_mul]
  have hm := Nat.mul_le_mul_right t h
  have hn := Nat.mul_le_mul_right (b*2) h
  rw [← Nat.mul_assoc] at h₂
  omega

open MulAction
variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω} {x : Fin m → G}

namespace Factors
variable (d : Factors N t S)

lemma cls_point (J : Subgroup G) (q : d.Classes J) : d.cls J (d.point J q) = q :=
  Subtype.ext (d.point_spec J q)

lemma point_injective (J : Subgroup G) : Injective (d.point J) :=
  (show LeftInverse (d.cls J) (d.point J) from d.cls_point J).injective

lemma fixed_label (J K : Subgroup G) {β : Ω → MulAut S} (hb : d.Describes J K β)
    (onto : ∀ i, Surjective (d.restriction K i)) (q : d.Classes J) :
    β (d.point J q) = 1 := by
  apply DFunLike.ext
  intro z
  obtain ⟨a,rfl⟩ := onto (d.point J q) z
  have e := hb a.val a.property (d.point J q)
  rw [d.cls_point] at e
  exact e

end Factors

end Tame.Lifting
