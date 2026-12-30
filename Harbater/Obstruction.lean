module
public import Harbater.ClassCount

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

lemma descend_fun {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Y] (f : X → Y) (hf : Continuous f) (hs : Surjective f)
    (a : X → Z) (ca : Continuous a) (ha : ∀ x y, f x = f y → a x = a y) :
    ∃ b : Y → Z, Continuous b ∧ ∀ x, b (f x) = a x := by
  let t := surjInv hs
  have ht : ∀ y, f (t y) = y := rightInverse_surjInv hs
  have h x := ha (t (f x)) x (ht _)
  refine ⟨a ∘ t,(hf.isClosedMap.isQuotientMap hf hs).continuous_iff.mpr ?_,h⟩
  exact ca.congr fun x => (h x).symm

lemma desc_pair {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Y] (f : X → Y) (hf : Continuous f) (hs : Surjective f)
    (a : X → X → Z) (ca : Continuous (uncurry a))
    (ha : ∀ x x' y y', f x = f x' → f y = f y' → a x y = a x' y') :
    ∃ b : Y → Y → Z, Continuous (uncurry b) ∧ ∀ x y, b (f x) (f y) = a x y := by
  obtain ⟨b,cb,hb⟩ := descend_fun (Prod.map f f) (hf.prodMap hf) (hs.prodMap hs)
    (uncurry a) ca (fun x y e => ha _ _ _ _ (congrArg Prod.fst e) (congrArg Prod.snd e))
  exact ⟨curry b,cb,fun x y => hb (x,y)⟩

omit [IsTopologicalGroup G] in
lemma diff_cycle (M : CRep R G) (a : G → M) (x y t : G) :
    M.ρ x (diff M a y t) - diff M a (x*y) t + diff M a x (y*t) - diff M a x y = 0 := by
  simp only [diff,map_mul,mul_apply_eq_comp,map_add,map_sub,mul_assoc]
  abel

lemma diff_cont (M : CRep R G) {a : G → M} (h : Continuous a) :
    Continuous (uncurry (diff M a)) :=
  ((continuous_ρ continuous_fst (h.comp continuous_snd)).sub
    (h.comp continuous_mul)).add (h.comp continuous_fst)

lemma obstruction [DiscreteTopology M] [CompactSpace H] [T2Space G]
    (hs : Surjective φ) (a : H → M) (ca : Continuous a)
    (l : ∀ n : H, φ n = 1 → ∀ x, a (n*x) = a x + (a n - a 1))
    (r : ∀ n : H, φ n = 1 → ∀ x, a (x*n) = a x + M.ρ (φ x) (a n - a 1)) :
    ∃ z : Two M, ∀ x y : H, diff (M.res φ) a x y = z.val (φ x) (φ y) := by
  let f := diff (M.res φ) a
  have e (x x' y y') (ex : φ x = φ x') (ey : φ y = φ y') : f x y = f x' y' := by
    let n := x*x'⁻¹
    let m := y'⁻¹*y
    have hn : φ n = 1 := by simp [n,ex]
    have hm : φ m = 1 := by simp [m,ey]
    calc f x y = f x' y := by
           conv_lhs => rw [show x = n*x' from (inv_mul_cancel_right x x').symm]
           change M.ρ (φ (n*x')) (a y) - a (n*x'*y) + a (n*x') = M.ρ (φ x') (a y) - a (x'*y) + a x'
           rw [mul_assoc n x' y,l n hn (x'*y),l n hn x',map_mul φ n x',hn,one_mul]; abel
         _ = f x' y' := by
           conv_lhs => rw [show y = y'*m from (mul_inv_cancel_left y' y).symm]
           change M.ρ (φ x') (a (y'*m)) - a (x'*(y'*m)) + a x' = M.ρ (φ x') (a y') - a (x'*y') + a x'
           rw [← mul_assoc x' y' m,r m hm y',r m hm (x'*y'),map_add,map_mul φ x' y',map_mul M.ρ,mul_apply_eq_comp]; abel
  obtain ⟨b,cb,hb⟩ := desc_pair φ φ.continuous hs f (diff_cont _ ca) e
  have cyc (x y t : G) : M.ρ x (b y t) - b (x*y) t + b x (y*t) - b x y = 0 := by
    obtain ⟨x,rfl⟩ := hs x
    obtain ⟨y,rfl⟩ := hs y
    obtain ⟨t,rfl⟩ := hs t
    rw [← map_mul,← map_mul,hb,hb,hb,hb]
    exact diff_cycle (M.res φ) a x y t
  obtain ⟨z,hz⟩ := Two.of_fun b cb cyc
  exact ⟨z,fun x y => (hb x y).symm.trans (hz _ _).symm⟩

#print axioms obstruction

end Harbater.Relations
