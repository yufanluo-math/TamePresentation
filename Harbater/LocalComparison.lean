module
public import Harbater.Inflation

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
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {B : Subgroup D}

/-- Local splittings on the quotient by B and the required number of
crossed homomorphisms on this quotient, in terms of pullbacks. -/
structure LocalSolutions (M : CRep R G) (q : D →ₜ* G) (B : Subgroup D) where
  sub : B ≤ q.ker
  a : Two M → D → M
  continuous : ∀ z, Continuous (a z)
  primitive : ∀ z x y, diff (M.res q) (a z) x y = z.val (q x) (q y)
  trivial : ∀ z x, x ∈ B → a z x = a z 1
  family : M → (M.res q).Z1
  inj : Injective family
  van : ∀ x n, n ∈ B → family x n = 0

namespace LocalSolutions
variable [DiscreteTopology M]
variable (u : Representatives φ M) (l : D →ₜ* H)
  (s : LocalSolutions M (φ.comp l) B)

def z1 (c : Parameters φ M) (x : M) : ((M.res φ).res l).Z1 :=
  Z1.mk (u.b c ∘ l - s.a (u.z c.1) + (s.family x : D → M))
    (((u.cb c).comp l.continuous |>.sub (s.continuous _)).add (s.family x).continuous)
    (fun y t => (diff_iff (M:=((M.res φ).res l)) (x:=y) (y:=t) (a:=u.b c ∘ l - s.a (u.z c.1) + (s.family x : D → M))).mp (by
      rw [diff_add,diff_sub,diff_comp,u.db]
      change (u.z c.1).val (φ (l y)) (φ (l t)) -
          diff (M.res (φ.comp l)) (s.a (u.z c.1)) y t +
          diff (M.res (φ.comp l)) (s.family x) y t = 0
      rw [s.primitive,diff_cocycle,add_zero,sub_eq_zero];rfl))

omit [IsTopologicalGroup D] in
lemma eval (c : Parameters φ M) (x : M) (n : D) :
    s.z1 u l c x n = u.b c (l n) - s.a (u.z c.1) n + s.family x n := rfl

omit [IsTopologicalGroup D] in
lemma separated (c : Parameters φ M) {x y : M} (e : s.z1 u l c x = s.z1 u l c y) :
    x = y := by
  apply s.inj
  apply Z1.ext
  intro n
  exact add_left_cancel (DFunLike.congr_fun e n)

omit [IsTopologicalGroup D] in
lemma unobserved {c d : Parameters φ M} {x y : M}
    (e : s.z1 u l c x = s.z1 u l d y) :
    B.map l.toMonoidHom ≤ silent (u.b c - u.b d) := by
  rintro _ ⟨n,hn,rfl⟩
  apply ((u.rel c).sub (u.rel d)).invisible (s.sub hn)
  have k (a b : Parameters φ M) (h i : M) (t : D) (ht : t ∈ B)
      (ee : s.z1 u l a h = s.z1 u l b i) :
      u.b a (l t) - u.b b (l t) = s.a (u.z a.1) 1 - s.a (u.z b.1) 1 := by
    have m := DFunLike.congr_fun ee t
    rw [s.eval,s.eval,s.van _ _ ht,s.van _ _ ht,add_zero,add_zero,
      s.trivial _ _ ht,s.trivial _ _ ht] at m
    exact sub_eq_sub_iff_sub_eq_sub.mp m
  have j := k c d x y 1 B.one_mem e
  rw [map_one] at j
  exact (k c d x y n hn e).trans j.symm

lemma vanishes (q : D →ₜ* G) (r : LocalSolutions M q B) (c : M.H 2) :
    M.restH q 2 c = 0 := by
  obtain ⟨z,rfl⟩ := Two.choose_rep c
  rw [← z.pull_cl,(z.pull q).zero_iff]
  exact ⟨r.a z,r.continuous z,fun x y => (r.primitive z x y).trans (z.pull_val _ _ _).symm⟩

end LocalSolutions
#print axioms LocalSolutions.unobserved

end Harbater.Relations
