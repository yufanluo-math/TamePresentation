module
public import Harbater.Lateral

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

lemma lift_part (x : El ((branch R p).obj d)) (y : El ((branch R q).obj d))
    (h : ap ((nextMap R q p).app d) x = ap ((lateral R p q).app d) y) :
    ∃ z : El ((branch R (p+q)).obj d),
      ap ((part R (show q ≤ p+q from le_add_self)).app d) z = y := by
  let j := eqToIso (sub_add_eq p q _ rfl d).symm
  rw [lateral_at] at h
  change ∃ z, ap (homologyMap ((shrink R (show q ≤ p+q from le_add_self)).app d) 0) z = y
  rw [shrink_eq]
  refine Harbater.Square.liftRight (model p R (d-q.val)) (model (p+q) R d)
    (model q R d) (consModel q [p] R d) _ (R.mapIso j) _
    ((res [p] R).naturality (up q d)) ?_ 0 y ?_
  · change _ = R.map j.hom ≫ _
    rw [← R.map_comp]; congr 1
  · erw [← h,← ap_comp,((consLES q [p] R d).exact₃ 0).zero,ap_zero]

/-- Middle exactness for the two face maps, without cohomological
vanishing assumptions on either face. -/
lemma match_iff (x : El ((branch R p).obj d)) (y : El ((branch R q).obj d)) :
    ap ((nextMap R q p).app d) x = ap ((lateral R p q).app d) y ↔
    ∃ z : El ((branch R (p+q)).obj d),
      ap ((part R (show p ≤ p+q from le_self_add)).app d) z = x ∧
      ap ((part R (show q ≤ p+q from le_add_self)).app d) z = y := by
  let a := (part R (show p ≤ p+q from le_self_add)).app d
  constructor
  · intro h
    obtain ⟨z,hz⟩ := lift_part x y h
    have e : ap ((nextMap R q p).app d) (x - ap a z) = 0 := by
      unfold a
      rw [map_sub,h,← ap_comp,compare_at,ap_comp,hz,sub_self]
    obtain ⟨u,hu⟩ := (FM.exact_mk_iff ..).mp (next_exact R q p d).exact _ e
    refine ⟨z + ap (Harbater.Slot.expand R p q d) u,?_,?_⟩
    · rw [map_add,← ap_comp,expand_part,hu]
      exact add_sub_cancel ..
    · rw [map_add,← ap_comp,(expand_exact R p q d).zero,ap_zero,add_zero,hz]
  · rintro ⟨z,rfl,rfl⟩
    rw [← ap_comp,← ap_comp,compare_at]

lemma unique_matching (hn : SlotNonneg R [p,q])
    (x : El ((branch R p).obj d)) (y : El ((branch R q).obj d))
    (h : ap ((nextMap R q p).app d) x = ap ((lateral R p q).app d) y) :
    ∃! z : El ((branch R (p+q)).obj d),
      ap ((part R (show p ≤ p+q from le_self_add)).app d) z = x ∧
      ap ((part R (show q ≤ p+q from le_add_self)).app d) z = y := by
  obtain ⟨z,hz⟩ := (match_iff ..).mp h
  refine ⟨z,hz,fun z' hz' => sub_eq_zero.mp (joint hn ?_ ?_)⟩
  · rw [map_sub,hz'.1,hz.1,sub_self]
  · rw [map_sub,hz'.2,hz.2,sub_self]

#print axioms unique_matching

end Harbater.Slot
