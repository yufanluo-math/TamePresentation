module
public import Harbater.NormalizeRight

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
variable {Q : Type} [Group Q] {f : G →* Q} {I : Subgroup G} [DiscreteTopology M]

omit [DiscreteTopology M] in
lemma right_constant (w : Two M) (h : ∀ x i, i ∈ I → w.val x i = 0)
    (x y i : G) (hi : i ∈ I) : w.val x (y*i) = w.val x y := by
  have e := w.cycle x y i
  rw [h _ _ hi,h _ _ hi,map_zero,sub_zero,zero_add] at e
  exact sub_eq_zero.mp e

omit [DiscreteTopology M] in
lemma move_inertia [hn : I.Normal] (w : Two M) (h : ∀ x i, i ∈ I → w.val x i = 0)
    (x i y : G) (hi : i ∈ I) : w.val x (i*y) = w.val x y := by
  rw [show i*y = y*(y⁻¹*i*y) by group, right_constant w h _ _ _ (hn.conj_mem' _ hi y)]

omit [DiscreteTopology M] in
lemma mixed [I.Normal] (w : Two M) (h : ∀ x i, i ∈ I → w.val x i = 0)
    (g i y : G) (hi : i ∈ I) : w.val (g*i) y = M.ρ g (w.val i y) + w.val g y := by
  have e := w.cycle g i y
  rw [move_inertia w h _ _ _ hi,h _ _ hi,sub_zero,sub_add_eq_add_sub,sub_eq_zero] at e
  exact e.symm

lemma second_normalization [I.Normal] (m : Mean I f M) (w : Two M)
    (h : ∀ x i, i ∈ I → w.val x i = 0)
    (small : ∀ x n, n ∈ f.ker → ∀ y, w.val (x*n) y = w.val x y) :
    ∃ (b : G → M) (u : Two M), Continuous b ∧ (∀ i ∈ I, b i = 0) ∧
      (∀ x y, u.val x y = w.val x y - diff M b x y) ∧
      (∀ x i, i ∈ I → u.val x i = 0) ∧
      (∀ i ∈ I, ∀ y, u.val i y = 0) := by
  let a (y : G) := m.av (fun i => w.val i y)
  let b (y : G) := - a y
  have ca : Continuous a := m.cont (fun y i => w.val i y)
    fun i => w.cont.comp (continuous_const.prodMk continuous_id)
  have cb : Continuous b := ca.neg
  have bi (i : G) (hi : i ∈ I) : b i = 0 := by
    change -m.av (fun g => w.val g i) = 0
    rw [show (fun g => w.val g i) = 0 from funext fun g => h _ i hi,map_zero,neg_zero]
  obtain ⟨u,hu⟩ := w.subtract b cb
  refine ⟨b,u,cb,bi,hu,?_,?_⟩
  · intro x i hi
    have e : b (x*i) = b x :=
      congrArg Neg.neg (congrArg m.av (funext fun g => right_constant w h g x i hi))
    rw [hu,h _ _ hi,diff,bi _ hi,e,map_zero,sub_add_cancel,sub_zero]
  · intro i hi y
    have e : b (i*y) = b y :=
      congrArg Neg.neg (congrArg m.av (funext fun g => move_inertia w h g i y hi))
    have s : m.av (fun t => w.val (i*t) y) =
        m.av ((fun t => M.ρ i (w.val t y)) + (fun _ => w.val i y)) :=
      m.cong fun t ht => mixed w h i t y ht
    rw [m.shift _ hi (fun t => w.val t y) (fun x n hn => small x n hn y),
        map_add,Mean.act,m.const] at s
    have t : a y = M.ρ i (a y) + w.val i y := s
    rw [hu,sub_eq_zero,diff,e,bi _ hi,add_zero]
    change w.val i y = M.ρ i (-a y) - -a y
    rw [map_neg,sub_neg_eq_add,neg_add_eq_sub]
    exact (sub_eq_iff_eq_add'.mpr t).symm

#print axioms second_normalization

end Harbater.Relations
