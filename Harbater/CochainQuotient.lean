module
public import Harbater.DegreeTwo
public import Harbater.Primary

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
open Set
lemma discrete_eq_open {X A : Type} [TopologicalSpace X] [TopologicalSpace A]
    [DiscreteTopology A] {f g : X → A} (hf : Continuous f) (hg : Continuous g) :
    IsOpen {x | f x = g x} :=
  (isOpen_discrete {p : A × A | p.1 = p.2}).preimage (hf.prodMk hg)

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Finite M] [DiscreteTopology M]

/-- A single finite quotient records both the action and the values
of a continuous two-cocycle. -/
lemma finite_record (z : Two M) : ∃ U : OpenNormalSubgroup G,
    (∀ g ∈ U, ∀ x : M, M.ρ g x = x) ∧
    (∀ g ∈ U, ∀ x y, z.val (x*g) y = z.val x y ∧ z.val x (y*g) = z.val x y) := by
  let T := G × ((G × G) × M)
  let a : T → G := fun w => w.1
  let x : T → G := fun w => w.2.1.1
  let y : T → G := fun w => w.2.1.2
  let m : T → M := fun w => w.2.2
  have ca : Continuous a := continuous_fst
  have cx : Continuous x := continuous_fst.comp (continuous_fst.comp continuous_snd)
  have cy : Continuous y := continuous_snd.comp (continuous_fst.comp continuous_snd)
  have cm : Continuous m := continuous_snd.comp continuous_snd
  have c (g h : T → G) (cg : Continuous g) (ch : Continuous h) :
      Continuous (fun w => z.val (g w) (h w)) := z.cont.comp (cg.prodMk ch)
  let V : Set T := {w | M.ρ (a w) (m w) = m w ∧
    z.val (x w * a w) (y w) = z.val (x w) (y w) ∧
    z.val (x w) (y w * a w) = z.val (x w) (y w)}
  have hv : IsOpen V := (discrete_eq_open (continuous_ρ ca cm) cm).inter
    ((discrete_eq_open (c _ _ (cx.mul ca) cy) (c _ _ cx cy)).inter
      (discrete_eq_open (c _ _ cx (cy.mul ca)) (c _ _ cx cy)))
  obtain ⟨u,v,op,_,hu,hv',h⟩ := generalized_tube_lemma (isCompact_singleton (x:=(1:G)))
    (isCompact_univ (X:=(G × G) × M)) hv (by
      rintro ⟨g,⟨p,b⟩⟩ ⟨rfl,_⟩
      change M.ρ 1 b = b ∧ z.val (p.1*1) p.2 = z.val p.1 p.2 ∧
        z.val p.1 (p.2*1) = z.val p.1 p.2
      simp)
  obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op (hu rfl)
  exact ⟨U, fun g hg t => (@h (g,((1,1),t)) ⟨hU hg,hv' trivial⟩).1,
    fun g hg l r => (@h (g,((l,r),0)) ⟨hU hg,hv' trivial⟩).2⟩

lemma pull_record (z : Two M) (φ : H →ₜ* G) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : H →* Q),
    IsOpen (f.ker : Set H) ∧ φ.ker ≤ f.ker ∧
    (∀ g ∈ f.ker, ∀ x : M.res φ, (M.res φ).ρ g x = x) ∧
    (∀ g ∈ f.ker, ∀ x y, (z.pull φ).val (x*g) y = (z.pull φ).val x y ∧
      (z.pull φ).val x (y*g) = (z.pull φ).val x y) := by
  obtain ⟨U,hU,v⟩ := finite_record z
  let f := (QuotientGroup.mk' U.toSubgroup).comp φ.toMonoidHom
  have hf (g : H) : g ∈ f.ker ↔ φ g ∈ U := QuotientGroup.eq_one_iff _
  have h' : (f.ker : Set H) = φ ⁻¹' (U : Set G) := Set.ext hf
  refine ⟨G ⧸ U.toSubgroup,inferInstance,inferInstance,f,h' ▸ ?_,?_,?_,?_⟩
  · exact U.toOpenSubgroup.isOpen.preimage φ.continuous
  · intro g hg
    rw [hf, show φ g = 1 from hg]
    exact U.one_mem
  · exact fun g hg => hU _ ((hf _).mp hg)
  · intro g hg x y
    simp only [Two.pull_val,map_mul]
    exact v _ ((hf _).mp hg) _ _

#print axioms pull_record

end Harbater.Relations
