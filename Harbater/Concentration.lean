module
public import Harbater.MayerVietoris
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic

@[expose] public noncomputable section
namespace Harbater.Slot
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.SharedCat BSD.P2
open _root_.CategoryTheory CategoryTheory Limits Subobject
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped List
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
variable {C T : Type*} [Category* C] [Abelian C]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {R : ChDiagram T C} {H : T ⥤ C} {d e : T} {p q b v : Cut T} {ps : List (Cut T)}

open FM
open scoped Cut


open HomologicalComplex
attribute [local instance 2000] Preorder.smallCategory

lemma triple_vanish (hv : ∀ d, InZero ((KSlot R [v,p]).obj d))
    (q : Cut T) (d : T) (n : ℤ) (hn : n ≠ 0) (hn' : n+1 ≠ 0) :
    IsZero (((KSlot R [v,p,q]).obj d).homology n) := by
  have h (d : T) (k : ℤ) (hk : k ≠ 0) :
      IsZero (((KSlot R [v,p]).obj d).homology k) := by
    have := (hv d).1
    have := (hv d).2
    rcases lt_or_gt_of_ne hk with l | r
    · exact CochainComplex.isZero_of_isGE _ 0 k l
    · exact CochainComplex.isZero_of_isLE _ 0 k r
  let e : [v,p,q].Perm [q,v,p] := List.perm_append_comm (l₁:=[v,p]) (l₂:=[q])
  have a := (SharedCat.Slot.consLES q [v,p] R d).isZero₃ n (h d _ hn) (h _ _ hn')
  exact (exactAt_iff_of_quasiIsoAt (((SharedCat.Slot.perm e).app R).app d).hom n).mpr
    ((exactAt_iff_isZero_homology ..).mpr a) |>.isZero_homology

/-- A guard suffices.  This argument does not assume a frame rule for p,q. -/
theorem degree_zero (hv : ∀ d, InZero ((KSlot R [v,p]).obj d))
    (g : IsGuard R [p,q] v) (d : T) :
    InZero ((KSlot R [p,q]).obj d) := by
  refine ⟨(CochainComplex.isGE_iff _ _).mpr ?_, (CochainComplex.isLE_iff _ _).mpr ?_⟩
  · intro n hn
    have l (e : T) : IsZero (((KSlot R [p,q]).obj (e-v.val)).homology n) := by
      have : Mono (homologyMap ((KSlot R [p,q]).map (backStep e v)) n) :=
        (SharedCat.Slot.consLES v [p,q] R e).mono_f n
        (triple_vanish hv q e _ (by omega) (by omega))
      exact IsZero.of_mono_eq_zero (homologyMap ((KSlot R [p,q]).map (backStep e v)) n)
        (g.map_eq_zero (sub_add_cancel ..).le _ n)
    apply (exactAt_iff_isZero_homology ..).mpr
    simpa using l (d+v.val)
  · intro n hn
    have : Epi (homologyMap ((KSlot R [p,q]).map (backStep d v)) n) :=
      (SharedCat.Slot.consLES v [p,q] R d).epi_f n
      (triple_vanish hv q d _ (by omega) (by omega))
    exact (exactAt_iff_isZero_homology ..).mpr
      (IsZero.of_epi_eq_zero (homologyMap ((KSlot R [p,q]).map (backStep d v)) n)
        (g.map_eq_zero (sub_add_cancel ..).le _ n))

#print axioms degree_zero

end Harbater.Slot
