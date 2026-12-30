module
public import Tame.GenerationLift

@[expose] public section

/-! Good lifts give actual crossed homomorphisms, even for nonabelian kernels. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

variable {N H : Subgroup G} [N.Normal]

omit [N.Normal] in
lemma unique_displacement (hd : H ⊓ N = ⊥) {g : G} {a b : N}
    (ha : (a : G) * g ∈ H) (hb : (b : G) * g ∈ H) : a = b := by
  have h : (a : G) * (b : G)⁻¹ ∈ H := by
    simpa only [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] using H.mul_mem ha (H.inv_mem hb)
  exact Subtype.ext (mul_inv_eq_one.mp ((H ⊓ N).eq_bot_iff_forall.mp hd _
    ⟨h,N.mul_mem a.property (N.inv_mem b.property)⟩))

theorem complement_cocycle (he : H ⊔ N = ⊤) (hd : H ⊓ N = ⊥) :
    ∃ c : Z1 (MulAut.conjNormal (H := N)), ∀ g, (c.val g : G) * g ∈ H := by
  have f (g : G) : ∃ a : N, (a : G) * g ∈ H := by
    have h : g ∈ N ⊔ H := by rw [sup_comm,he]; exact mem_top _
    obtain ⟨a,ha,b,hb,e⟩ := mem_sup_of_normal_left.mp h
    refine ⟨⟨a⁻¹,N.inv_mem ha⟩,?_⟩
    change a⁻¹ * g ∈ H
    rw [← e,inv_mul_cancel_left]
    exact hb
  choose c hc using f
  refine ⟨⟨c,?_⟩,hc⟩
  intro x y
  apply unique_displacement hd (hc (x*y))
  change ((c x : G) * (x * (c y : G) * x⁻¹)) * (x*y) ∈ H
  rw [show ((c x : G) * (x * (c y : G) * x⁻¹)) * (x*y) =
    ((c x : G) * x) * ((c y : G) * y) by group]
  exact H.mul_mem (hc x) (hc y)

def FullAction (N H : Subgroup G) : Prop :=
  ∀ g : G, ∃ h ∈ H, ∀ a ∈ N, g * a * g⁻¹ = h * a * h⁻¹

theorem normal_inf (hf : FullAction N H) : (H ⊓ N).Normal := by
  constructor
  intro a ha g
  obtain ⟨h,hh,e⟩ := hf g
  refine ⟨?_,Subgroup.Normal.conj_mem (H := N) a ha.2 g⟩
  rw [e a ha.2]
  exact H.mul_mem (H.mul_mem hh ha.1) (H.inv_mem hh)

lemma disjoint_chief (hc : IsChief N) (hp : H ⊔ N = ⊤)
    (hne : H ≠ ⊤) (hf : FullAction N H) : H ⊓ N = ⊥ := by
  rcases hc.2 _ (normal_inf hf) inf_le_right with d|d
  · exact d
  have e : N ≤ H := d.symm.le.trans inf_le_left
  exact (hne ((sup_eq_left.mpr e).symm.trans hp)).elim

open scoped IsMulCommutative in
lemma fullAction_abelian [IsMulCommutative N] (h : H ⊔ N = ⊤) : FullAction N H := by
  intro g
  obtain ⟨b,hb,a,ha,e⟩ := mem_sup_of_normal_right.mp (show g ∈ H ⊔ N by rw [h]; exact mem_top _)
  refine ⟨b,hb,fun c hc => ?_⟩
  have hc' : a*c = c*a := congrArg Subtype.val
    (mul_comm (⟨a,ha⟩ : N) (⟨c,hc⟩ : N))
  rw [← e,mul_inv_rev,mul_assoc b a c,hc']
  group

end Tame.Lifting
