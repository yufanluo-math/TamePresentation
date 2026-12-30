module
public import Harbater.Average
public import Harbater.Obstruction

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

lemma Two.subtract (z : Two M) (b : G → M) (cb : Continuous b) :
    ∃ w : Two M, ∀ x y, w.val x y = z.val x y - diff M b x y := by
  apply Two.of_fun _ (z.cont.sub (diff_cont M cb))
  intro x y t
  have hz := z.cycle x y t
  have hb := diff_cycle M b x y t
  rw [map_sub]
  exact (by
    calc
      _ = (M.ρ x (z.val y t) - z.val (x*y) t + z.val x (y*t) - z.val x y) -
        (M.ρ x (diff M b y t) - diff M b (x*y) t + diff M b x (y*t) - diff M b x y) := by abel
      _ = 0 := by rw [hz,hb,sub_self])

omit [IsTopologicalGroup G] [DiscreteTopology M] in
lemma Mean.act (m : Mean I f M) (g : G) (u : G → M) :
    m.av (fun i => M.ρ g (u i)) = M.ρ g (m.av u) :=
  m.comm (M.ρ g).toAddMonoidHom u

lemma first_normalization (m : Mean I f M) (z : Two M)
    (triv : ∀ n ∈ f.ker, ∀ x : M, M.ρ n x = x)
    (small : ∀ n ∈ f.ker, ∀ x y, z.val (x*n) y = z.val x y ∧ z.val x (y*n) = z.val x y) :
    ∃ (b : G → M) (w : Two M), Continuous b ∧
      (∀ n ∈ f.ker, b n = b 1) ∧
      (∀ x y, w.val x y = z.val x y - diff M b x y) ∧
      (∀ x i, i ∈ I → w.val x i = 0) ∧
      (∀ x n, n ∈ f.ker → ∀ y, w.val (x*n) y = w.val x y) := by
  let b (x : G) := m.av (z.val x)
  have cb : Continuous b := m.cont _ fun i => z.cont.comp (continuous_id.prodMk continuous_const)
  have bn (x n : G) (hn : n ∈ f.ker) : b (x*n) = b x :=
    congrArg m.av (funext fun y => (small n hn x y).1)
  obtain ⟨w,hw⟩ := z.subtract b cb
  refine ⟨b,w,cb,fun n hn => by simpa using bn 1 n hn,hw,?_,?_⟩
  · intro x i hi
    have e : (fun j => M.ρ x (z.val i j)) - z.val (x*i) +
        (fun j => z.val x (i*j)) = (fun _ => z.val x i) :=
      funext fun j => sub_eq_zero.mp (z.cycle x i j)
    have a := congrArg m.av e
    rw [map_add,map_sub,Mean.act,m.shift _ hi (z.val x) (fun y n hn =>
      (small n hn x y).2),m.const] at a
    rw [hw,sub_eq_zero]
    exact a.symm
  · intro x n hn y
    have hy : y⁻¹*n*y ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,show f n = 1 from hn,mul_one,inv_mul_cancel]
    have t : b (x*n*y) = b (x*y) := by
      rw [show x*n*y = x*y*(y⁻¹*n*y) by group,bn _ _ hy]
    rw [hw,hw,(small _ hn x y).1,diff,diff,bn _ _ hn,t,map_mul,mul_apply_eq_comp,triv _ hn]

#print axioms first_normalization

end Harbater.Relations
