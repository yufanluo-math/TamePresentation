module
public import Harbater.CochainQuotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PTEuler.GAb.Hom

@[expose] public noncomputable section
namespace Harbater.Relations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function Subgroup
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.Common
variable {G Q A : Type} [Group G] [Group Q] [AddCommGroup A] [TopologicalSpace A]
  {I : Subgroup G} {f : G →* Q}

/-- Integration over one finite inertia quotient, using chosen lifts.
Left invariance is only asserted for integrands on this quotient. -/
structure Mean (I : Subgroup G) (f : G →* Q) (A : Type)
    [AddCommGroup A] [TopologicalSpace A] where
  av : (G → A) →+ A
  const : ∀ a, av (fun _ => a) = a
  comm : ∀ (l : A →+ A) (u : G → A), av (fun i => l (u i)) = l (av u)
  cong : ∀ {u v}, (∀ i ∈ I, u i = v i) → av u = av v
  shift : ∀ g ∈ I, ∀ u : G → A, (∀ x n, n ∈ f.ker → u (x*n) = u x) →
    av (fun i => u (g*i)) = av u
  cont : ∀ {X : Type} [TopologicalSpace X] (u : X → G → A),
    (∀ i, Continuous (fun x => u x i)) → Continuous (fun x => av (u x))

def buildMean [DiscreteTopology A] [Finite Q] {p : ℕ}
    (hp : Nat.Coprime p (Nat.card (I.map f))) (hk : KilledBy p A) : Mean I f A := by
  let J := I.map f
  letI : Fintype J := Fintype.ofFinite _
  choose s hs es using fun j : J => (show ∃ i ∈ I, f i = j.val from j.prop)
  let a := p.gcdB (Nat.card J)
  let av : (G → A) →+ A := {
    toFun := fun u => a • ∑ j : J, u (s j)
    map_zero' := by simp
    map_add' := fun u v => by simp [Finset.sum_add_distrib,smul_add] }
  refine ⟨av,?_,?_,?_,?_,?_⟩
  · intro x
    change a • ∑ _j : J, x = _
    rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card]
    exact PTEuler.GAb.bezout_avg hp hk x
  · intro l u
    change a • ∑ j : J, l (u (s j)) = l (a • ∑ j : J, u (s j))
    rw [map_zsmul,map_sum]
  · intro u v h
    change a • ∑ j : J, u (s j) = a • ∑ j : J, v (s j)
    exact congrArg _ (Finset.sum_congr rfl (fun j _ => h _ (hs j)))
  · intro g hg u hu
    let b : J := ⟨f g,mem_map_of_mem f hg⟩
    have e (j : J) : u (g * s j) = u (s (b*j)) := by
      have h : (s (b*j))⁻¹ * (g*s j) ∈ f.ker := by
        rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,es,es]
        exact inv_mul_cancel _
      rw [← hu (s (b*j)) _ h,mul_inv_cancel_left]
    change a • ∑ j : J, u (g*s j) = a • ∑ j : J, u (s j)
    simp only [e]
    exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft b) (fun j => u (s j)))
  · intro X _ u cu
    change Continuous (fun x => a • ∑ j : J, u x (s j))
    exact (continuous_finsetSum _ (fun j _ => cu (s j))).const_smul a

#print axioms buildMean

end Harbater.Relations
