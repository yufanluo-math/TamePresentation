module
public import Harbater.Obstruction
public import Harbater.LowerRelations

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

def SimpleModule (M : CRep ℤ G) : Prop :=
  Nontrivial M ∧ ∀ B : AddSubgroup M, (∀ g : G, ∀ b ∈ B, M.ρ g b ∈ B) → B = ⊥ ∨ B = ⊤

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma SimpleModule.res (h : SimpleModule M) (hs : Surjective φ) : SimpleModule (M.res φ) := by
  refine ⟨h.1,fun B hb => h.2 B ?_⟩
  intro g
  obtain ⟨x,rfl⟩ := hs g
  exact hb x

structure Model (φ : H →ₜ* G) (f : H →* Q) (A : Subgroup Q) [A.Normal] (M : CRep ℤ G) where
  e : A ≃ M
  mul : ∀ a b, e (a*b) = e a + e b
  act : ∀ x : H, ∀ a, e (MulAut.conjNormal (f x) a) = M.ρ (φ x) (e a)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma Model.one (a : Model φ f A M) : a.e 1 = 0 := by
  have h := a.mul 1 1
  rw [one_mul] at h
  exact (add_right_cancel (h.symm.trans (zero_add _).symm))

lemma openKer_continuous {J : Type*} [Group J] [TopologicalSpace J]
    {g : H →* J} (h : IsOpen (g.ker : Set H)) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (continuousAt_const (y := g x)).congr_of_eventuallyEq
  filter_upwards [((h.preimage ((continuous_const (y:=x⁻¹)).mul continuous_id)).mem_nhds
    (show x⁻¹*x ∈ g.ker from by rw [inv_mul_cancel];exact one_mem _))] with y hy
  change g (x⁻¹*y) = 1 at hy
  rw [map_mul,map_inv,inv_mul_eq_one] at hy
  exact hy.symm

open scoped IsMulCommutative in
lemma model_exists [CompactSpace H] [T2Space G] (hs : Surjective φ)
    (ho : IsOpen (f.ker : Set H)) (ab : IsMulCommutative A)
    (ct : ∀ n ∈ φ.ker.map f, ∀ a ∈ A, Commute n a) :
    ∃ M : CRep ℤ G, DiscreteTopology M ∧ Nonempty (Model φ f A M) := by
  let u : H →* MulAut A := (MulAut.conjNormal (H:=A)).comp f
  have sub : φ.ker ≤ u.ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    ext a
    change f x * a.val * (f x)⁻¹ = a.val
    rw [(ct _ (mem_map_of_mem f hx) _ a.prop).eq,mul_inv_cancel_right]
  have op : IsOpen (u.ker : Set H) := Subgroup.isOpen_mono (by
    intro x hx
    change MulAut.conjNormal (f x) = (1 : MulAut A)
    rw [MonoidHom.mem_ker.mp hx,map_one]) ho
  let : TopologicalSpace (MulAut A) := ⊥
  let : DiscreteTopology (MulAut A) := ⟨rfl⟩
  obtain ⟨t,ht,he⟩ := desc φ.continuous hs u (openKer_continuous op) sub
  let ρ : Representation ℤ G (Additive A) :=
    { toFun := fun g => (t g).toMonoidHom.toAdditive.toIntLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g g' => by rw [map_mul]; rfl }
  have c (x : Additive A) : ∀ᶠ g in 𝓝 (1 : G), ρ g x = x := by
    filter_upwards [(ht.isOpen_preimage _ (isOpen_discrete {t 1})).mem_nhds
      (show (1:G) ∈ t ⁻¹' {t 1} from rfl)] with g hg
    change t g = t 1 at hg
    change Additive.ofMul (t g x.toMul) = x
    rw [hg,map_one];rfl
  let : TopologicalSpace (Additive A) := ⊥
  let : DiscreteTopology (Additive A) := ⟨rfl⟩
  refine ⟨CRep.ofDiscrete ρ c,inferInstance,⟨⟨Additive.ofMul,fun _ _ => rfl,?_⟩⟩⟩
  intro x a
  change Additive.ofMul (u x a) = Additive.ofMul (t (φ x) a)
  rw [← he x]; rfl

#print axioms model_exists

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
lemma Model.simple (L : Model φ f A M) (hf : Surjective f) (hc : IsChief A) : SimpleModule M := by
  have := A.nontrivial_iff_ne_bot.mpr hc.1
  refine ⟨L.e.injective.nontrivial,fun B hb => ?_⟩
  let J : Subgroup Q :=
    { carrier := {x | ∃ a : A, a.val = x ∧ L.e a ∈ B}
      one_mem' := ⟨1,rfl,L.one.symm ▸ B.zero_mem⟩
      mul_mem' := by
        rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb'⟩
        exact ⟨a*b,rfl,(L.mul a b).symm ▸ B.add_mem ha hb'⟩
      inv_mem' := by
        rintro _ ⟨a,rfl,ha⟩
        have e : L.e a⁻¹ = -L.e a := eq_neg_of_add_eq_zero_left
          ((L.mul _ _).symm.trans (by rw [inv_mul_cancel,L.one]))
        exact ⟨a⁻¹,rfl,e.symm ▸ B.neg_mem ha⟩ }
  have jn : J.Normal := by
    constructor
    rintro _ ⟨a,rfl,ha⟩ q
    obtain ⟨x,rfl⟩ := hf q
    exact ⟨MulAut.conjNormal (f x) a,rfl,(L.act _ _).symm ▸ hb _ _ ha⟩
  rcases hc.2 J jn (by rintro _ ⟨a,rfl,_⟩;exact a.prop) with e|e
  · left
    apply eq_bot_iff.mpr
    intro b h
    obtain ⟨a,rfl⟩ := L.e.surjective b
    have h' : a.val ∈ J := ⟨a,rfl,h⟩
    have z : a = 1 := Subtype.ext (mem_bot.mp (e.le h'))
    rw [z,L.one]
    exact AddSubgroup.zero_mem _
  · right
    apply eq_top_iff.mpr
    intro b _
    obtain ⟨a,rfl⟩ := L.e.surjective b
    obtain ⟨d,hd,hd'⟩ := e.ge a.prop
    exact (Subtype.ext hd : d = a) ▸ hd'

#print axioms Model.simple

end Harbater.Relations
