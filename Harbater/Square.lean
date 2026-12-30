module
public import Harbater.Corner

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

def squareHomotopy (s : ConeModel f x) (t : ConeModel i y)
    (k : A₀ ⟶ A) (sq : f ≫ g = h ≫ i) (hc : s.map t h g sq = c)
    (left : l ≫ 𝟙 _ = (k ≫ h) ≫ i) (right : l ≫ y = (k ≫ f ≫ x) ≫ c) :
    Homotopy
      (mappingCone.map l i (k ≫ h) (𝟙 _) left ≫ t.iso.inv ≫ inr c)
      (mappingCone.map l c (k ≫ f ≫ x) y right) := by
  let α := (Cochain.ofHom k).comp
    ((inl f).comp (Cochain.ofHom s.iso.inv) (add_zero _)) (zero_add _)
  have he : δ (-1) 0 α = Cochain.ofHom (k ≫ f ≫ x) := by
    unfold α
    rw [δ_ofHom_comp,δ_comp_ofHom,δ_inl,← Cochain.ofHom_comp,← Cochain.ofHom_comp,
        assoc, s.comm_inv]
  refine mappingCone.descHomotopy l _ _ (α.comp (inl c) (by decide)) 0 ?_ ?_
  · rw [δ_comp α (inl c) _ 0 0 (-1) (by decide) (by decide) (by decide),he,δ_inl]
    simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
       Cochain.comp_zero, add_zero]
    subst c
    ext n m hn
    subst m
    simp [α, ConeModel.map, mappingCone.map]
  · rw [inr_map_assoc, inr_map, id_comp, ← assoc, t.comm_inv]
    simp

lemma square (s : ConeModel f x) (t : ConeModel i y) (m : ConeModel l z)
    (n : ConeModel g r) (u : ConeModel c v)
    (a : A₀ ⟶ D) (b : A₀ ⟶ B) (k : A₀ ⟶ A)
    (sq : f ≫ g = h ≫ i) (hc : s.map t h g sq = c)
    (left : l ≫ 𝟙 _ = a ≫ i) (right : l ≫ 𝟙 _ = b ≫ g)
    (w : g ≫ y = x ≫ c) (ha : a = k ≫ h) (hb : b = k ≫ f) (j : ℤ) :
    homologyMap (m.map t a (𝟙 _) left) j ≫ homologyMap v j =
    homologyMap (m.map n b (𝟙 _) right) j ≫ homologyMap (n.map u x y w) j := by
  subst a b
  have h₀ := squareHomotopy s t k sq hc left
    (by simpa only [comp_id, assoc, w] using congrArg (· ≫ y) right)
  rw [← homologyMap_comp,← homologyMap_comp,ConeModel.map_comp]
  simp only [ConeModel.map,assoc,id_comp,← u.comm_inv]
  rw [← assoc _ _ u.iso.inv, ← assoc _ _ u.iso.inv]
  simp only [homologyMap_comp]
  have hh := h₀.homologyMap_eq j
  simp only [homologyMap_comp] at hh
  simp only [assoc]
  rw [← assoc _ _ (homologyMap u.iso.inv j),← assoc _ _ (homologyMap u.iso.inv j),hh]

end Harbater.Square
