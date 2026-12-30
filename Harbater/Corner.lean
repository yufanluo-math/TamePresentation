module
public import Harbater.Splice

@[expose] public noncomputable section
namespace Harbater.Slot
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

abbrev corner (R : ChDiagram T C) (p q : Cut T) := H0 (KSlot R [p,q])

def nextMap (R : ChDiagram T C) (p q : Cut T) : branch R q ⟶ corner R p q :=
  Functor.whiskerRight (SharedCat.Slot.addCut p [q] R) (HomologicalComplex.homologyFunctor _ _ 0)

def readPair (R : ChDiagram T C) (p q : Cut T) : H0 R ⟶ corner R p q :=
  test R q ≫ nextMap R p q

lemma readPair_app (R : ChDiagram T C) (p q : Cut T) (d : T) :
    (readPair R p q).app d = (test R q).app d ≫ (nextMap R p q).app d := rfl

lemma readPair_res (R : ChDiagram T C) (p q : Cut T) (d : T) :
    (readPair R p q).app d =
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).map
        ((SharedCat.Slot.res [p,q] R).app d) := by
  rw [← SharedCat.Slot.res_addCut, NatTrans.comp_app, Functor.map_comp]
  rfl

lemma pair_swap {x : El ((H0 R).obj d)} (h : ap ((readPair R p q).app d) x = 0) :
    ap ((readPair R q p).app d) x = 0 := by
  rw [readPair_res] at h ⊢
  erw [← SharedCat.Slot.res_perm (List.Perm.swap q p []) R,
    NatTrans.comp_app,Functor.map_comp,ap_comp,h,map_zero]

lemma next_exact (R : ChDiagram T C) (p q : Cut T) (d : T) :
    ExactPair ((branch R q).map (backStep d p)) ((nextMap R p q).app d) :=
  (SharedCat.Slot.consLES p [q] R d).exact₂ 0

lemma next_ker (R : ChDiagram T C) (p q : Cut T) (d : T) :
    kernelSubobject ((nextMap R p q).app d) = incImage (branch R q) d p := by
  rw [incImage_eq,FM.ext_iff]
  intro x
  rw [mem_kernelSubobject,mem_imageSubobject]
  refine ⟨(FM.exact_mk_iff ..).mp (next_exact R p q d).exact x,?_⟩
  rintro ⟨y,rfl⟩
  rw [← ap_comp,(next_exact R p q d).zero,ap_zero]

lemma pair_ker (R : ChDiagram T C) (p q : Cut T) (d : T) :
    kernelSubobject ((readPair R p q).app d) =
      pull ((test R q).app d) (incImage (branch R q) d p) := by
  rw [readPair_app,Subobject.kernel_comp,next_ker]

lemma pair_iff {x : El ((H0 R).obj d)} :
    ap ((test R q).app d) x ∈ incImage (branch R q) d p ↔
    ap ((readPair R p q).app d) x = 0 := by
  rw [← mem_kernelSubobject,pair_ker,mem_pull]

lemma pair_bound (R : ChDiagram T C) (p q : Cut T) (d : T) :
    incImage (H0 R) d q ⊔ incImage (H0 R) d p ≤ kernelSubobject ((readPair R p q).app d) := by
  rw [pair_ker,← push_le_iff_le_pull,push_sup]
  apply sup_le _ (incImage_push (test R q) d p)
  rw [← ker_test,← pull_bot]
  exact (push_pull_le ..).trans bot_le

lemma corner_vanish (hz : IsZero ((branch R p).obj (d-q.val))) {x : El ((H0 R).obj d)}
    (h : ap ((test R q).app d) x ∈ incImage (branch R q) d p) :
    x ∈ incImage (H0 R) d p := by
  have k := pair_swap (pair_iff.mp h)
  rw [readPair_app,ap_comp] at k
  have : Mono ((nextMap R q p).app d) := (next_exact R q p d).mono_iff.mpr (hz.eq_of_src ..)
  exact mem_inc.mpr (injective_ap ((nextMap R q p).app d) (k.trans (map_zero _).symm))

lemma blank_of_remote {u : Cut T} (h : SlotAcyclic R [u,p])
    (z : IsZero ((H0 R).obj (d-u.val)))
    (z' : IsZero ((cohom R 1).obj (d-u.val-p.val))) :
    IsZero ((branch R p).obj d) := by
  have t : IsZero ((branch R p).obj (d-u.val)) :=
    ((core R p).les _).isZero₃ 0 z z'
  have f : IsIso ((branch R p).map (backStep d u)) :=
    h.iso (sub_add_cancel ..) (backStep d u) 0
  exact t.of_iso (asIso ((branch R p).map (backStep d u))).symm

#print axioms corner_vanish
#print axioms blank_of_remote

end Harbater.Slot
