module
public import Harbater.ActionModel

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
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : CRep ℤ G}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {φ : H →ₜ* G}
open Tame Tame.Lifting Subgroup Filter Topology
variable {Q : Type} [Group Q] {I A : Subgroup Q} [I.Normal] [A.Normal] {f : H →* Q}

lemma coset_coord (I : Subgroup Q) [I.Normal] :
    ∃ a : Q → I, ∀ (n : I) (x : Q), a (n.val * x) = n * a x := by
  let q := QuotientGroup.mk' I
  let s := surjInv (QuotientGroup.mk'_surjective I)
  have hs : ∀ u, q (s u) = u := rightInverse_surjInv _
  let a (x : Q) : I := ⟨x * (s (q x))⁻¹, (QuotientGroup.eq_one_iff _).mp (by
    change q _ = _
    rw [map_mul,map_inv,hs,mul_inv_cancel])⟩
  refine ⟨a,fun n x => Subtype.ext ?_⟩
  change n.val * x * (s (q (n.val * x)))⁻¹ = n.val * (x * (s (q x))⁻¹)
  rw [map_mul,show q n.val = 1 from (QuotientGroup.eq_one_iff _).mpr n.prop,one_mul,mul_assoc]

lemma Model.count (L : Model φ f A M) [CompactSpace H] [T2Space G]
    [DiscreteTopology M] [Finite M] [Finite (M.H 2)] [Finite M.Z1] [Finite Q]
    {d : ℕ} (gen : GeneratedBy H d) (hs : Surjective φ)
    (ho : IsOpen (f.ker : Set H)) (eq : I = φ.ker.map f) :
    Nat.card (Equivariant I A) * Nat.card M.Z1 ≤ Nat.card (M.H 2) * Nat.card A ^ d := by
  obtain ⟨s,es⟩ := coset_coord I
  let a (w : Equivariant I A) (x : H) := L.e (w.val (s (f x)))
  have ca (w) : Continuous (a w) := by
    let : TopologicalSpace Q := ⊥
    let : DiscreteTopology Q := ⟨rfl⟩
    exact (continuous_of_discreteTopology (f := fun x => L.e (w.val (s x)))).comp
      (openKer_continuous ho)
  have e (w : Equivariant I A) (n : H) (hn : f n ∈ I) (x : H) :
      a w (n*x) = a w x + L.e (w.val ⟨f n,hn⟩) := by
    unfold a
    rw [map_mul,es ⟨_,hn⟩,map_mul,L.mul,add_comm]
  have e1 (w : Equivariant I A) (n : H) (hn : f n ∈ I) :
      a w n - a w 1 = L.e (w.val ⟨f n,hn⟩) := by
    have h := e w n hn 1
    rw [mul_one] at h
    rw [h,add_sub_cancel_left]
  have hn (n) (h : φ n = 1) : f n ∈ I := eq.ge (mem_map_of_mem f h)
  have ex (w : Equivariant I A) : ∃ z : Two M, ∀ x y,
      diff (M.res φ) (a w) x y = z.val (φ x) (φ y) := by
    apply obstruction hs (a w) (ca w)
    · intro n h x
      rw [e1 _ _ (hn _ h),e _ _ (hn _ h)]
    intro n h x
    let m : I := ⟨f n,hn _ h⟩
    let t := MulAut.conjNormal (f x) m
    have he : a w (x*n) = L.e (w.val (s (t.val * f x))) := by
      unfold a t
      rw [map_mul,MulAut.conjNormal_apply,inv_mul_cancel_right]
    rw [e1 _ _ (hn _ h),he,es,map_mul,L.mul,add_comm]
    exact congrArg (a w x + ·) ((congrArg L.e (w.prop (f x) m)).trans (L.act x _))
  choose z hz using ex
  rw [Nat.card_congr L.e]
  refine class_count gen hs z a ca hz ?_
  intro w v e0
  apply Subtype.ext
  apply MonoidHom.ext
  rintro ⟨y,hy⟩
  obtain ⟨x,hx,rfl⟩ := eq.le hy
  apply L.e.injective
  exact (e1 w x hy).symm.trans ((e0 x hx).trans (e1 v x hy))

#print axioms Model.count

end Harbater.Relations
