module
public import Harbater.PairPadding

@[expose] public noncomputable section
namespace Tame.Lifting
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

open MulAction
variable {Ω S : Type u} [MulAction G Ω] [Group S] {N : Subgroup G} [N.Normal]
  {t : Transversal G Ω} {x : Fin m → G}

namespace Factors
variable (d : Factors N t S)

abbrev RootKernel := (d.proj t.pt).ker

lemma root_split (n : d.RootKernel) : d.split n.val t.pt = 1 :=
  (MonoidHom.mem_ker.mp n.property)

lemma root_card [Finite G] [Finite S] [Finite Ω] :
    Nat.card d.RootKernel = Nat.card S ^ (Nat.card Ω - 1) := by
  have : Nonempty Ω := ⟨t.pt⟩
  have e := kernel_card (d.proj t.pt) (d.proj_onto t.pt)
  rw [Nat.card_congr d.split.toEquiv,Nat.card_fun] at e
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=S))
  rw [← pow_succ',Nat.sub_add_cancel Nat.card_pos]
  exact e.symm

def rotate (x : Fin m → G) (n : N) (a : Fin m → N) (j : Fin m) : N :=
  n * a j * (actN N (x j) n)⁻¹

lemma rotate_value (x : Fin m → G) (n : N) (a : Fin m → N) (j : Fin m) :
    liftTuple N x (rotate x n a) j = (n:G) * liftTuple N x a j * (n:G)⁻¹ := by
  change (n:G) * (a j:G) * (x j * (n:G) * (x j)⁻¹)⁻¹ * x j =
    (n:G) * ((a j:G) * x j) * (n:G)⁻¹
  group

lemma rotate_subgroup (n : N) (a : Fin m → N) :
    span (liftTuple N x (rotate x n a)) =
      (span (liftTuple N x a)).map (MulAut.conj (n:G)).toMonoidHom := by
  rw [map_span]
  exact congrArg span (funext (rotate_value x n a))

lemma rotate_full (n : d.RootKernel) (a : d.Choices x) :
    d.Full (span (liftTuple N x (rotate x n.val a.val))) := by
  intro s
  obtain ⟨w,hw,he⟩ := a.property s
  let u : t.stab := ⟨(n.val:G), (mem_stabilizer_iff.mpr (d.trivial _ _))⟩
  have eu : d.phi u = 1 := by
    rw [← t.loop_stab u]
    change d.label (n.val:G) t.pt = 1
    rw [label_inner,d.root_split,map_one]
  refine ⟨u * w * u⁻¹,?_,?_⟩
  · rw [rotate_subgroup]
    exact ⟨w.val,hw,rfl⟩
  · rw [map_mul,map_mul,map_inv,eu,he,inv_one,one_mul,mul_one]

def changeRoot (a : d.Choices x) (n : d.RootKernel) : d.Choices x :=
  ⟨rotate x n.val a.val,d.rotate_full n a⟩

end Factors

end Tame.Lifting
