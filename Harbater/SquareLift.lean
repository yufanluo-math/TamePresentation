module
public import Harbater.Square

@[expose] public noncomputable section
namespace Harbater.Square
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.SharedCat
open _root_.CategoryTheory CategoryTheory Category Limits
open _root_.CochainComplex CochainComplex mappingCone HomComplex HomologicalComplex
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.defeqAttrib.useBackward true
variable {C : Type*} [Category* C] [Abelian C]
variable {A₀ A B D E X Y Z U V : CochainComplex C ℤ}
  {f : A ⟶ B} {g : B ⟶ E} {h : A ⟶ D} {i : D ⟶ E} {l : A₀ ⟶ E}
  {x : B ⟶ X} {y : E ⟶ Y} {z : E ⟶ Z} {r : E ⟶ U}
  {c : X ⟶ Y} {v : Y ⟶ V}

open FM

/-- If a class on the second face agrees on the corner with one on the first,
it lifts to the union.  The first class may be corrected afterwards. -/
lemma liftRight (s : ConeModel f x) (m : ConeModel l z)
    (n : ConeModel g r) (u : ConeModel c v)
    (b : A₀ ⟶ B) (k : A₀ ≅ A)
    (right : l ≫ 𝟙 _ = b ≫ g)
    (w : g ≫ y = x ≫ c) (hb : b = k.hom ≫ f) (j : ℤ)
    (β : El (U.homology j))
    (van : ap (u.les.δ j) (ap (homologyMap (n.map u x y w) j) β) = 0) :
    ∃ ξ : El (Z.homology j), ap (homologyMap (m.map n b (𝟙 _) right) j) ξ = β := by
  rw [← ap_comp,(n.ladder u x y w).comm₃,ap_comp] at van
  obtain ⟨η,hη⟩ := (FM.exact_mk_iff ..).mp (s.les.exact₂ (j+1)).exact _ van
  let h := ap (homologyMap k.inv (j+1)) η
  have he : ap (homologyMap b (j+1)) h = ap (n.les.δ j) β := by
    unfold h
    rw [← ap_comp,← homologyMap_comp,hb,Iso.inv_hom_id_assoc,hη]
  have hy : ap (homologyMap l (j+1)) h = 0 := by
    have e : l = b ≫ g := by simpa using right
    rw [e,homologyMap_comp,ap_comp,he,← ap_comp,(n.les.exact₁ j).zero,ap_zero]
  obtain ⟨ξ,hξ⟩ := (FM.exact_mk_iff ..).mp (m.les.exact₁ j).exact _ hy
  let a := m.map n b (𝟙 _) right
  have eβ : ap (n.les.δ j) (β - ap (homologyMap a j) ξ) = 0 := by
    unfold a
    rw [map_sub,← ap_comp,(m.ladder n b (𝟙 _) right).comm₃,ap_comp,hξ,he,sub_self]
  obtain ⟨ζ,hζ⟩ := (FM.exact_mk_iff ..).mp (n.les.exact₃ j).exact _ eβ
  refine ⟨ξ + ap (homologyMap z j) ζ,?_⟩
  rw [map_add,← ap_comp,← homologyMap_comp,ConeModel.comp_map,id_comp,hζ]
  exact add_sub_cancel .. 
#print axioms liftRight

end Harbater.Square
