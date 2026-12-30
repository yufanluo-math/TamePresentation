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

open MulAction
variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω} {x : Fin m → G}

namespace Factors
variable (d : Factors N t S)

def principal (N : Subgroup G) [N.Normal] (n : N) : Z1 (actN N) :=
  ⟨fun g => n * actN N g n⁻¹,by
    intro g w
    simp only [map_mul,MulAut.mul_apply,map_inv]
    group⟩

lemma principal_on (a n : N) :
    (principal N n).val (a : G) * a = MulAut.conj n a := by
  change n * (a * n⁻¹ * a⁻¹) * a = n * a * n⁻¹
  group

include d in
lemma principal_inj [IsSimpleGroup S] (ha : ¬ IsMulCommutative S) :
    Injective (principal N) := by
  intro a b he
  apply d.split.injective
  funext i
  apply simple_faithful ha
  apply DFunLike.ext
  intro z
  obtain ⟨u,rfl⟩ := d.proj_onto i z
  have e : MulAut.conj a u = MulAut.conj b u := by rw [← principal_on,← principal_on,he]
  have q := congrArg (fun w => d.split w i) e
  change d.split (a*u*a⁻¹) i = d.split (b*u*b⁻¹) i at q
  rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv] at q
  exact q

include d in
lemma exponent_at_least_one [Finite G] [IsSimpleGroup S]
    (ha : ¬ IsMulCommutative S) {c : ℝ} (hb : LogBound G c) : 1 ≤ c := by
  have : Nontrivial N := (d.proj_onto t.pt).nontrivial
  have h : Abundant G 1 := ⟨N,inferInstance,inferInstance,inferInstance,actN N,
    by rw [pow_one]; exact Nat.card_le_card_of_injective _ (d.principal_inj ha)⟩
  simpa only [Nat.cast_one] using h.le hb

lemma inside_card [Finite S] [IsSimpleGroup S] (ha : ¬ IsMulCommutative S) :
    Nat.card d.inside ≤ Nat.card (MulAut d.inside) := by
  have : IsSimpleGroup d.inside := (d.identifyInside ha).symm.isSimpleGroup
  have h := (d.identifyInside ha).isMulCommutative.not.mp ha
  exact Nat.card_le_card_of_injective _ (simple_faithful h)

end Factors

end Tame.Lifting
