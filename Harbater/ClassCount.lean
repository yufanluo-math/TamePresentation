module
public import Harbater.DegreeTwo
public import Harbater.Free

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
open Tame

lemma zero_generators [T2Space M] {d : ℕ} {x : Fin d → G}
    (gen : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤)
    (z : M.Z1) (hz : ∀ i, z (x i) = 0) (g : G) : z g = 0 := by
  let U : Subgroup G :=
    { carrier := {a | z a = 0}
      one_mem' := z.one
      mul_mem' := by
        intro a b ha hb
        change z (a*b) = 0
        rw [z.mul,show z a = 0 from ha,show z b = 0 from hb,map_zero,zero_add]
      inv_mem' := by
        intro a ha
        change z a⁻¹ = 0
        rw [z.inv,show z a = 0 from ha,map_zero,neg_zero] }
  have hs : Subgroup.closure (Set.range x) ≤ U := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact hz _
  have e := Subgroup.topologicalClosure_minimal _ hs (isClosed_eq z.continuous continuous_const)
  rw [gen] at e
  exact e (Subgroup.mem_top g)

lemma diff_unique [T2Space M] {d : ℕ} {x : Fin d → G}
    (gen : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤)
    {a b : G → M} (ha : Continuous a) (hb : Continuous b)
    (e : ∀ g h, diff M a g h = diff M b g h) (hx : ∀ i, a (x i) = b (x i)) :
    a = b := by
  let z : M.Z1 := .mk (a-b) (ha.sub hb) fun g h => diff_iff.mp (by rw [diff_sub,e,sub_self])
  funext g
  exact sub_eq_zero.mp (zero_generators gen z (fun i => sub_eq_zero.mpr (hx i)) g)

lemma finite_crossed [Finite M] [DiscreteTopology M] {d : ℕ} (gen : GeneratedBy G d) :
    Finite M.Z1 := by
  obtain ⟨x,hx⟩ := gen
  refine Finite.of_injective (fun z : M.Z1 => fun i => z (x i)) ?_
  intro z w h
  exact DFunLike.coe_injective (diff_unique hx z.continuous w.continuous
    (fun g t => by rw [diff_cocycle,diff_cocycle]) (congrFun h))

/-- The cochain-level inequality suffices even when the source has relations. -/
lemma class_count [DiscreteTopology M] [Finite M] [Finite (M.H 2)] [Finite M.Z1]
    {d : ℕ} (gen : GeneratedBy H d) (hs : Surjective φ)
    {A : Type} [Finite A] (z : A → Two M) (b : A → H → M) (cb : ∀ i, Continuous (b i))
    (db : ∀ i x y, diff (M.res φ) (b i) x y = (z i).val (φ x) (φ y))
    (sep : ∀ i j, (∀ x : H, φ x = 1 → b i x - b i 1 = b j x - b j 1) → i = j) :
    Nat.card A * Nat.card M.Z1 ≤ Nat.card (M.H 2) * Nat.card M ^ d := by
  obtain ⟨t,ht⟩ := gen
  choose rep hr using (fun c : M.H 2 => Two.choose_rep c)
  let c (i : A) := (z i).cl
  choose a ca da using fun i => ((z i).eq_iff (rep (c i))).mp (hr (c i)).symm
  let u (i : A) (w : M.Z1) : H → M := b i - (a i ∘ φ) + (w ∘ φ)
  have cu (i w) : Continuous (u i w) :=
    ((cb i).sub ((ca i).comp φ.continuous)).add (w.continuous.comp φ.continuous)
  have du (i w x y) : diff (M.res φ) (u i w) x y = (rep (c i)).val (φ x) (φ y) := by
    unfold u
    rw [diff_add,diff_sub,db,diff_comp,diff_comp,da,diff_cocycle,add_zero,sub_sub_cancel]
  let j : A × M.Z1 → (M.H 2) × (Fin d → M) := fun x => (c x.1,u x.1 x.2 ∘ t)
  have ij : Injective j := by
    rintro ⟨i,w⟩ ⟨k,v⟩ e
    obtain ⟨ec,ee⟩ := Prod.mk.inj e
    have he := diff_unique (M:= M.res φ) ht (cu i w) (cu k v)
      (fun x y => by rw [du,du,ec]) (fun l => congrFun ee l)
    have eq (x : H) (hx : φ x = 1) : b i x - b i 1 = b k x - b k 1 := by
      have hh := congrArg (fun f : H → M => f x - f 1) he
      simp only [u,Pi.add_apply,Pi.sub_apply,comp_apply,hx,map_one,Z1.one,add_zero,
        sub_sub_sub_cancel_right] at hh
      exact hh
    obtain rfl := sep i k eq
    apply congrArg (Prod.mk i)
    apply Z1.ext
    intro g
    obtain ⟨x,rfl⟩ := hs g
    exact add_left_cancel (congrFun he x)
  have := Fintype.ofFinite M
  have h := Nat.card_le_card_of_injective j ij
  rw [Nat.card_prod,Nat.card_prod,show Nat.card (Fin d → M) = Nat.card M ^ d by
    simp [Nat.card_eq_fintype_card]] at h
  exact h

#print axioms class_count

end Harbater.Relations
