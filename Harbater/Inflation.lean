module
public import Harbater.Silent

@[expose] public noncomputable section
namespace Harbater.Relations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.Common BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1800000
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : CRep R G}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {φ : H →ₜ* G}
variable [DiscreteTopology M]

abbrev InfKernel (φ : H →ₜ* G) (M : CRep R G) :=
  (M.restH φ 2).hom.ker

abbrev CokerZ (φ : H →ₜ* G) (M : CRep R G) :=
  (M.res φ).Z1 ⧸ (M.restZ1 φ).range

abbrev Parameters (φ : H →ₜ* G) (M : CRep R G) :=
  (InfKernel φ M) × CokerZ φ M

lemma lift_kernel (x : InfKernel φ M) :
    ∃ (z : Two M) (a : H → M), z.cl = x.val ∧ Continuous a ∧
      ∀ s t, diff (M.res φ) a s t = z.val (φ s) (φ t) := by
  obtain ⟨z,hz⟩ := Two.choose_rep x.val
  have he : (z.pull φ).cl = 0 := by rw [z.pull_cl,hz]; exact x.prop
  obtain ⟨a,c,h⟩ := (z.pull φ).zero_iff.mp he
  exact ⟨z,a,hz,c,fun s t => (h s t).trans (z.pull_val φ s t)⟩

structure Representatives (φ : H →ₜ* G) (M : CRep R G) where
  z : InfKernel φ M → Two M
  a : InfKernel φ M → H → M
  hz : ∀ c, (z c).cl = c.val
  ca : ∀ c, Continuous (a c)
  da : ∀ c s t, diff (M.res φ) (a c) s t = (z c).val (φ s) (φ t)

lemma has_representatives (φ : H →ₜ* G) (M : CRep R G) [DiscreteTopology M] :
    Nonempty (Representatives φ M) := by
  choose z a hz ca da using fun c : InfKernel φ M => lift_kernel c
  exact ⟨⟨z,a,hz,ca,da⟩⟩

namespace Representatives
variable (u : Representatives φ M)

def b (c : Parameters φ M) : H → M := u.a c.1 + (c.2.out : (M.res φ).Z1)

omit [DiscreteTopology M] in
lemma cb (c : Parameters φ M) : Continuous (u.b c) :=
  (u.ca c.1).add (Z1.continuous _)

omit [DiscreteTopology M] in
lemma db (c : Parameters φ M) (s t : H) :
    diff (M.res φ) (u.b c) s t = (u.z c.1).val (φ s) (φ t) := by
  unfold b
  rw [diff_add,u.da,diff_cocycle,add_zero]

omit [DiscreteTopology ↑M] in
lemma rel (c : Parameters φ M) : Relative φ M (u.b c) := by
  intro x x' y y' hx hy
  rw [u.db,u.db,hx,hy]

lemma separate [CompactSpace H] [T2Space G] (hs : Surjective φ)
    (c d : Parameters φ M) (h : φ.ker ≤ silent (u.b c - u.b d)) : c = d := by
  obtain ⟨a,ca,e⟩ := Relative.descends (M:=M) hs ((u.cb c).sub (u.cb d)) h
  have eq : c.1 = d.1 := by
    apply Subtype.ext
    rw [← u.hz,← u.hz]
    apply ((u.z _).eq_iff (u.z _)).mpr
    refine ⟨a,ca,?_⟩
    intro x y
    obtain ⟨x,rfl⟩ := hs x
    obtain ⟨y,rfl⟩ := hs y
    rw [← diff_comp φ,show a ∘ φ = u.b c - u.b d from funext e,diff_sub,u.db,u.db]
  refine Prod.ext eq ?_
  have sub : (c.2.out - d.2.out : (M.res φ).Z1) ∈ (M.restZ1 φ).range := by
    apply (M.mem_range_restZ1 φ (φ.continuous.isClosedMap.isQuotientMap φ.continuous hs) _).mpr
    intro n hn
    have he := of_silent (h (show n ∈ φ.ker from hn))
    simp only [b,Pi.sub_apply,Pi.add_apply,eq,Z1.one,add_zero,sub_self,
      add_sub_add_left_eq_sub] at he
    exact he
  exact (Submodule.Quotient.mk_out c.2).symm.trans
    (((Submodule.Quotient.eq _).mpr sub).trans (Submodule.Quotient.mk_out d.2))

end Representatives
#print axioms Representatives.separate

omit [DiscreteTopology M] in
lemma parameters_card (M : CRep R G) (hs : Surjective φ) :
    Nat.card (Parameters φ M) * Nat.card M.Z1 =
    Nat.card (InfKernel φ M) * Nat.card (M.res φ).Z1 := by
  rw [Nat.card_prod,mul_assoc,
    Nat.card_congr (LinearEquiv.ofInjective (M.restZ1 φ) (M.restZ1_injective φ hs)).toEquiv]
  exact congrArg (Nat.card (InfKernel φ M) * ·)
    ((Nat.mul_comm _ _).trans (M.restZ1 φ).range.card_eq_card_quotient_mul_card.symm)

#print axioms parameters_card

end Harbater.Relations
