module
public import Tame.GenerationLift
public import Mathlib.GroupTheory.GroupAction.ConjAct

@[expose] public noncomputable section
namespace Harbater.Relations
open Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Tame Tame.Lifting Function Subgroup
variable {Q : Type*} [Group Q] {N A H : Subgroup Q} [N.Normal] [A.Normal] [H.Normal]
  {r : ℕ}

def Equivariant (N A : Subgroup Q) [N.Normal] [A.Normal] :=
  {f : N →* A // ∀ q : Q, ∀ n : N,
    f (MulAut.conjNormal q n) = MulAut.conjNormal q (f n)}

instance [Finite Q] : Finite (Equivariant N A) := by
  exact Finite.of_injective (fun u : Equivariant N A => (u.val : N → A))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))

def emptyMap (N A : Subgroup Q) [N.Normal] [A.Normal] : Equivariant N A :=
  ⟨1,fun _ _ => (map_one _).symm⟩

lemma retract (ha : A ≤ N) (hs : A ⊔ H = N) (hd : Disjoint A H) :
    ∃ f : Equivariant N A, (∀ a : A, f.val (inclusion ha a) = a) ∧
      ∀ n : N, n.val ∈ H → f.val n = 1 := by
  let π := QuotientGroup.mk' H
  have inj : Injective (fun a : A => π a.val) := by
    intro a b he
    apply Subtype.ext
    apply div_eq_one.mp
    apply Subgroup.mem_bot.mp
    apply hd.le_bot
    refine ⟨A.div_mem a.prop b.prop,(QuotientGroup.eq_one_iff _).mp ?_⟩
    change π _ = 1
    rw [map_div,div_eq_one]
    exact he
  have ex (x : N) : ∃ a : A, π a.val = π x.val := by
    have hx := mem_sup_of_normal_right.mp (show x.val ∈ A ⊔ H from hs.ge x.prop)
    obtain ⟨a,ha,b,hb,e⟩ := hx
    refine ⟨⟨a,ha⟩,?_⟩
    change π a = π x.val
    rw [← e,map_mul,show π b = 1 from (QuotientGroup.eq_one_iff _).mpr hb,mul_one]
  choose f hf using ex
  let p : N →* A :=
    { toFun := f
      map_one' := inj (hf 1)
      map_mul' := fun a b => inj (by
        change π (f (a*b)).val = π _
        rw [hf,coe_mul,coe_mul,map_mul,map_mul,hf,hf]) }
  have eq (q : Q) (n : N) : p (MulAut.conjNormal q n) = MulAut.conjNormal q (p n) := by
    apply inj
    change π (f _).val = π (MulAut.conjNormal q (f n)).val
    rw [hf,MulAut.conjNormal_apply,MulAut.conjNormal_apply,map_mul,map_mul,
      map_mul,map_mul,hf]
  refine ⟨⟨p,eq⟩,fun a => inj (hf (inclusion ha a)),fun n hn => inj ?_⟩
  change π (f n).val = π 1
  rw [hf,map_one]
  exact (QuotientGroup.eq_one_iff _).mpr hn

#print axioms retract

end Harbater.Relations
