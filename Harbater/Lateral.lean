module
public import Harbater.SquareLift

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


open SharedCat.Slot HomologicalComplex
attribute [local instance 2000] Preorder.smallCategory

def lateral (R : ChDiagram T C) (p q : Cut T) : branch R q ⟶ corner R q p :=
  Functor.whiskerRight
    (((slot [q]).map (res [p] R)) ≫ (appendIso [q] [p] R).inv)
    (homologyFunctor _ _ 0)

lemma lateral_at (R : ChDiagram T C) (p q : Cut T) (d : T) :
    (lateral R p q).app d =
    homologyMap ((model q R d).map (consModel q [p] R d)
      ((res [p] R).app (d-q.val)) ((res [p] R).app d)
      ((res [p] R).naturality (up q d))) 0 := by
  change homologyMap (_ ≫ _) 0 = _
  congr 1
  symm
  apply ConeModel.map_eq
  change (_ ≫ (appendIso [q] [p] R).inv.app d) ≫
    (appendIso [q] [p] R).hom.app d ≫ (oneAt q ((slot [p]).obj R) d).hom = _
  rw [Category.assoc,Iso.inv_hom_id_app_assoc,oneAt_naturality]
  rfl

lemma compare_at (R : ChDiagram T C) (p q : Cut T) (d : T) :
    (part R (show p ≤ p+q from le_self_add)).app d ≫ (nextMap R q p).app d =
    (part R (show q ≤ p+q from le_add_self)).app d ≫ (lateral R p q).app d := by
  rw [lateral_at]
  let j := eqToIso (sub_add_eq p q _ rfl d).symm
  have P (a : Cut T) (h : a ≤ p+q) :
      (part R h).app d = homologyMap ((model (p+q) R d).map (model a R d)
        (R.map (down a (p+q) h d)) (𝟙 _)
        (by rw [Category.comp_id, ← R.map_comp]; congr 1)) 0 :=
    congrArg (fun f => homologyMap f 0) (shrink_eq a (p+q) R h d)
  rw [P p,P q]
  apply Harbater.Square.square (model p R (d-q.val)) (model p R d) (model _ R d)
    (model q R d) (consModel q [p] R d) _ _ (R.map j.hom)
    (up_square p p R (up q d) (below p (up q d)))
  · exact (map_eq_trans p R (up q d)).symm
  · rw [← R.map_comp]; congr 1
  · rw [← R.map_comp]; congr 1

end Harbater.Slot
