module
public import Harbater.LowCochains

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

/-- Two-cocycles, with the inhomogeneous convention of CRep. -/
structure Two (M : CRep R G) where
  c : M.cochains.X 2
  dc : M.cochains.d 2 (2+1) c = 0

def diff (M : CRep R G) (a : G → M) (x y : G) : M := M.ρ x (a y) - a (x*y) + a x

omit [IsTopologicalGroup G] in
lemma diff_sub (a b : G → M) (x y : G) :
    diff M (a-b) x y = diff M a x y - diff M b x y := by
  simp only [diff,Pi.sub_apply,map_sub]; abel

omit [IsTopologicalGroup G] in
lemma diff_add (a b : G → M) (x y : G) :
    diff M (a+b) x y = diff M a x y + diff M b x y := by
  simp only [diff,Pi.add_apply,map_add]; abel

omit [IsTopologicalGroup G] in
lemma diff_iff {a : G → M} {x y : G} :
    diff M a x y = 0 ↔ a (x*y) = a x + M.ρ x (a y) := by
  unfold diff
  rw [sub_add_eq_add_sub,sub_eq_zero,add_comm,eq_comm]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma diff_comp (φ : H →ₜ* G) (a : G → M) (x y : H) :
    diff (M.res φ) (a ∘ φ) x y = diff M a (φ x) (φ y) := by
  simp only [diff,comp_apply,map_mul]; rfl

omit [IsTopologicalGroup G] in
lemma diff_cocycle (a : M.Z1) (x y : G) : diff M a x y = 0 := diff_iff.mpr (a.mul _ _)

namespace Two
variable (z w : Two M)
def val (x y : G) : M := ev2 z.c x y
def cl : M.H 2 := M.cochains.cls 2 z.c z.dc
def pull (φ : H →ₜ* G) : Two (M.res φ) :=
  ⟨(M.rest φ).f 2 z.c, CochainComplex.d_f_zero _ _ _ z.dc⟩

lemma pull_val (φ : H →ₜ* G) (x y : H) :
    (z.pull φ).val x y = z.val (φ x) (φ y) := by
  change z.c (φ ∘ ![x,y]) = z.c ![φ x, φ y]
  rw [show φ ∘ ![x,y] = ![φ x, φ y] by ext i;fin_cases i <;> rfl]

lemma pull_cl (φ : H →ₜ* G) : (z.pull φ).cl = M.restH φ 2 z.cl :=
  (CochainComplex.homologyMap_cls _ _ _ _).symm

lemma choose_rep (x : M.H 2) : ∃ z : Two M, z.cl = x := by
  obtain ⟨c,h,e⟩ := M.cochains.exists_cls 2 x
  exact ⟨⟨c,h⟩,e⟩

lemma cycle (x y t : G) : M.ρ x (z.val y t) - z.val (x*y) t +
    z.val x (y*t) - z.val x y = 0 := (cycle2_iff _).mp z.dc x y t

lemma cont [DiscreteTopology M] : Continuous (uncurry z.val) :=
  (lc_ev2 z.c).continuous

lemma of_fun [DiscreteTopology M] (f : G → G → M)
    (h : Continuous (uncurry f)) (e : ∀ x y t,
      M.ρ x (f y t) - f (x*y) t + f x (y*t) - f x y = 0) :
    ∃ z : Two M, ∀ x y, z.val x y = f x y :=
  ⟨⟨chain2 f ((IsLocallyConstant.iff_continuous _).mpr h),(cycle2_iff _).mpr e⟩,fun _ _ => rfl⟩

variable [DiscreteTopology M]

lemma eq_iff : z.cl = w.cl ↔ ∃ a : G → M, Continuous a ∧
    ∀ x y, diff M a x y = z.val x y - w.val x y := by
  rw [cl,cl,CochainComplex.cls_eq_iff' _ 2 _ _ 1 rfl]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨ev1 b,(lc_ev1 b).continuous,fun x y => ?_⟩
    exact (ev2_d b x y).symm.trans (congrArg (fun c => ev2 c x y) hb)
  · rintro ⟨a,ha,h⟩
    let b := chain1 (M:=M) a ((IsLocallyConstant.iff_continuous _).mpr ha)
    exact ⟨b,ext2 fun x y => (ev2_d b x y).trans (h x y)⟩

lemma zero_iff : z.cl = 0 ↔ ∃ a : G → M, Continuous a ∧
    ∀ x y, diff M a x y = z.val x y := by
  let u : Two M := ⟨0,map_zero _⟩
  have e : u.cl = 0 := M.cochains.cls_zero 2
  have k (x y : G) : u.val x y = 0 := rfl
  simp only [← e,eq_iff,k,sub_zero]

end Two
#print axioms Two.pull_cl
#print axioms Two.eq_iff

end Harbater.Relations
