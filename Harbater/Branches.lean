module
public import Harbater.Incidence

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
open scoped Cut

abbrev branch (R : ChDiagram T C) (p : Cut T) := H0 (KSlot R [p])

def core (R : ChDiagram T C) (p : Cut T) : HCuts R (KSlot R [p]) p where
  π i := Functor.whiskerRight (SharedCat.Slot.res [p] R)
    (HomologicalComplex.homologyFunctor _ _ i)
  les := SharedCat.Slot.les p R
  ladder _ v := SharedCat.Slot.map_ladder p R v

def test (R : ChDiagram T C) (p : Cut T) : H0 R ⟶ branch R p := (core R p).π 0

lemma ker_test (R : ChDiagram T C) (p : Cut T) (d : T) :
    kernelSubobject ((test R p).app d) = incImage (H0 R) d p :=
  (core R p).img _ _

lemma mem_inc {x : El ((H0 R).obj d)} :
    x ∈ incImage (H0 R) d p ↔ ap ((test R p).app d) x = 0 := by
  rw [← ker_test, mem_kernelSubobject]

def part (R : ChDiagram T C) (h : p ≤ q) : branch R q ⟶ branch R p :=
  Functor.whiskerRight (SharedCat.Slot.shrink R h) (HomologicalComplex.homologyFunctor _ _ 0)

lemma test_part (R : ChDiagram T C) (h : p ≤ q) (d : T) :
    (test R q).app d ≫ (part R h).app d = (test R p).app d := by
  let F := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
  change F.map ((SharedCat.Slot.res [q] R).app d) ≫ F.map ((SharedCat.Slot.shrink R h).app d) = _
  rw [← F.map_comp, ← NatTrans.comp_app, SharedCat.Slot.res_shrink]
  rfl

lemma part_part (R : ChDiagram T C) (h : p ≤ q) (k : q ≤ b) (d : T) :
    (part R k).app d ≫ (part R h).app d = (part R (h.trans k)).app d := by
  let F := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
  change F.map ((SharedCat.Slot.shrink R k).app d) ≫ F.map ((SharedCat.Slot.shrink R h).app d) = _
  rw [← F.map_comp, ← NatTrans.comp_app, SharedCat.Slot.shrink_comp]
  rfl

lemma part_self (R : ChDiagram T C) (p : Cut T) (d : T) :
    (part R (le_refl p)).app d = 𝟙 _ := by
  unfold part
  rw [SharedCat.Slot.shrink_refl]
  exact (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).map_id _

def expand (R : ChDiagram T C) (p q : Cut T) (d : T) :
    (branch R p).obj (d-q.val) ⟶ (branch R (p+q)).obj d :=
  HomologicalComplex.homologyMap (SharedCat.Slot.expand p q (p+q) R rfl d) 0

lemma expand_part (R : ChDiagram T C) (p q : Cut T) (d : T) :
    expand R p q d ≫ (part R (show p ≤ p+q from le_self_add)).app d =
      (branch R p).map (backStep d q) := by
  let F := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0
  change F.map (SharedCat.Slot.expand p q (p+q) R rfl d) ≫
    F.map ((SharedCat.Slot.shrink R (SharedCat.Slot.le_l p q _ rfl)).app d) = _
  rw [← F.map_comp, SharedCat.Slot.expand_shrink]
  rfl

lemma expand_exact (R : ChDiagram T C) (p q : Cut T) (d : T) :
    ExactPair (expand R p q d) ((part R (show q ≤ p+q from le_add_self)).app d) :=
  (SharedCat.Slot.addLES p q _ R rfl d).exact₂ 0

lemma joint (h : SlotNonneg R [p,q]) {x : El ((branch R (p+q)).obj d)}
    (hp : ap ((part R (show p ≤ p+q from le_self_add)).app d) x = 0)
    (hq : ap ((part R (show q ≤ p+q from le_add_self)).app d) x = 0) : x = 0 := by
  obtain ⟨y,rfl⟩ := (FM.exact_mk_iff ..).mp (expand_exact R p q d).exact x hq
  rw [← ap_comp,expand_part] at hp
  have : Mono ((branch R p).map (backStep d q)) :=
    (h.perm (.swap ..)).cutMono_cons _
  have e := injective_ap ((branch R p).map (backStep d q)) (hp.trans (map_zero _).symm)
  rw [e,map_zero]

lemma splice (h : IsGuard R [q,p] v) (d : T)
    (x : El ((branch R p).obj (d-v.val))) :
    ∃ z : El ((branch R (p+q)).obj d),
      ap ((part R (show p ≤ p+q from le_self_add)).app d) z =
        ap ((branch R p).map (backStep d v)) x ∧
      ap ((part R (show q ≤ p+q from le_add_self)).app d) z = 0 := by
  have k : incImage (branch R p) d v ≤ incImage (branch R p) d q := h.image_cons d 0
  rw [incImage_eq,incImage_eq,FM.le_iff] at k
  obtain ⟨y,hy⟩ := (mem_imageSubobject ..).mp (k ((mem_imageSubobject ..).mpr ⟨x,rfl⟩))
  refine ⟨ap (expand R p q d) y,?_,?_⟩
  · rw [← ap_comp,expand_part,hy]
  · rw [← ap_comp,(expand_exact R p q d).zero,ap_zero]

#print axioms joint
#print axioms splice

end Harbater.Slot
