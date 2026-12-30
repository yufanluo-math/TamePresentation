module
public import Harbater.LocalComparison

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
variable {ι : Type} [Fintype ι] {D : ι → Type}
  [∀ i, Group (D i)] [∀ i, TopologicalSpace (D i)]
  (l : ∀ i, D i →ₜ* H) (B : ∀ i, Subgroup (D i))
  [DiscreteTopology M] [CompactSpace H] [T2Space G]

omit [Fintype ι] in
/-- Restrict pairs consisting of a class in the kernel of inflation
and a choice of primitive modulo inflated cocycles. -/
lemma restriction_injection (hs : Surjective φ)
    (s : ∀ i, LocalSolutions M (φ.comp (l i)) (B i))
    (detect : ∀ a : H → M, Continuous a → Relative φ M a →
       (∀ i, (B i).map (l i).toMonoidHom ≤ silent a) → φ.ker ≤ silent a) :
    ∃ j : (Parameters φ M × (ι → M)) → ∀ i, ((M.res φ).res (l i)).Z1, Injective j := by
  obtain ⟨u⟩ := has_representatives φ M
  let j (x : Parameters φ M × (ι → M)) (i : ι) := (s i).z1 u (l i) x.1 (x.2 i)
  refine ⟨j,?_⟩
  rintro ⟨c,x⟩ ⟨d,y⟩ he
  have e : c = d := u.separate hs c d (detect _ ((u.cb c).sub (u.cb d))
    ((u.rel c).sub (u.rel d)) (fun i => (s i).unobserved u (l i) (x:=x i) (y:=y i) (congrFun he i)))
  subst d
  exact congrArg (Prod.mk c) (funext fun i => (s i).separated u (l i) c (congrFun he i))

lemma card_linear {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] (f : V →ₗ[R] W) :
    Nat.card V = Nat.card f.ker * Nat.card f.range :=
  f.ker.card_eq_card_quotient_mul_card.trans (congrArg (Nat.card f.ker * ·)
    (Nat.card_congr f.quotKerEquivRange.toEquiv))

lemma restriction_count [Finite M] [Finite ((M.res φ).H 2)]
    [∀ i, Finite ((M.res φ).res (l i)).Z1] (hs : Surjective φ)
    (s : ∀ i, LocalSolutions M (φ.comp (l i)) (B i))
    (detect : ∀ a : H → M, Continuous a → Relative φ M a →
       (∀ i, (B i).map (l i).toMonoidHom ≤ silent a) → φ.ker ≤ silent a) :
    Finite (M.H 2) ∧ Nat.card (M.H 2) * Nat.card (M.res φ).Z1 * Nat.card M ^ Fintype.card ι ≤
      Nat.card (M.restH φ 2).hom.range * Nat.card M.Z1 *
        ∏ i, Nat.card ((M.res φ).res (l i)).Z1 := by
  obtain ⟨j,hj⟩ := restriction_injection l B hs s detect
  have : Finite (InfKernel φ M) := Finite.of_injective
    (fun k => j ((k,0),0)) (fun _ _ e => (Prod.mk.inj (Prod.mk.inj (hj e)).1).1)
  have eq := card_linear (M.restH φ 2).hom
  have p : Nat.card (M.H 2) ≠ 0 := by rw [eq]; exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  refine ⟨Nat.finite_of_card_ne_zero p,?_⟩
  have h := Nat.card_le_card_of_injective j hj
  rw [Nat.card_prod,Nat.card_fun,Nat.card_pi,Nat.card_eq_fintype_card (α:=ι)] at h
  rw [eq]
  calc
    _ = Nat.card (M.restH φ 2).hom.range * (Nat.card (InfKernel φ M) * Nat.card (M.res φ).Z1) *
       Nat.card M ^ Fintype.card ι := by unfold InfKernel; ac_rfl
    _ = Nat.card (M.restH φ 2).hom.range * Nat.card M.Z1 *
      (Nat.card (Parameters φ M) * Nat.card M ^ Fintype.card ι) := by
      rw [← parameters_card M hs]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h

#print axioms restriction_count

end Harbater.Relations
