module
public import Harbater.SlotObstruction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank

@[expose] public noncomputable section
namespace Harbater.Slot
open OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open BSD BSD.SharedCat BSD.P2
open scoped Classical Cut ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts
open Subobject FM
variable {C T : Type*} [Category* C] [Abelian C]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {R : ChDiagram T C} {H : T ⥤ C} {d e : T} {p q b v : Cut T} {ps : List (Cut T)}
variable {w u : Cut T} {X : Subobject (H.obj d)}

variable [LengthInf C]

lemma rk_sum {U V W : C} {f : U ⟶ V} {g : V ⟶ W} (h : ExactPair f g) :
    elen V = erk f + erk g := (erk_add_erk h.exact).symm

lemma smaller_rank {U V W Z : C} {f : U ⟶ V} {g : V ⟶ W} {a : Z ⟶ V}
    (h : ExactPair f g) (ha : a ≫ g = 0) : erk a ≤ erk f := by
  rw [← esize_imageSubobject,← esize_imageSubobject]
  apply esize_mono
  apply FM.le_iff.mpr
  intro x hx
  obtain ⟨y,rfl⟩ := (mem_imageSubobject ..).mp hx
  rw [mem_imageSubobject]
  exact (FM.exact_mk_iff ..).mp h.exact _ (by rw [← ap_comp,ha,ap_zero])

/-- Cost of a sum via two long exact sequences. No vanishing of the
positive cohomology of either individual restriction is required. -/
lemma les_price {A B F D G : ℤ → C}
    {f : ∀ n, A n ⟶ B n} {g : ∀ n, B n ⟶ F n}
    {h : ∀ n, A n ⟶ D n} {k : ∀ n, D n ⟶ G n}
    (s : LES f g) (t : LES h k) (l : ∀ n, B n ⟶ D n)
    (comm : ∀ n, f n ≫ l n = h n) :
    elen (D 0) + elen (F 0) ≤ elen (B 0) + elen (G 0) := by
  have e : erk (h 0) ≤ erk (f 0) := (comm 0) ▸ erk_comp_le_left _ _
  have e' : erk (s.δ 0) ≤ erk (t.δ 0) := by
    apply smaller_rank (t.exact₁ 0)
    rw [← comm,← Category.assoc,(s.exact₁ 0).zero,zero_comp]
  rw [rk_sum (t.exact₂ 0),rk_sum (s.exact₃ 0),rk_sum (s.exact₂ 0),rk_sum (t.exact₃ 0)]
  refine le_trans (add_le_add (add_le_add e le_rfl) (add_le_add le_rfl e')) ?_
  exact le_of_eq (by ac_rfl)

lemma branch_price (R : ChDiagram T C) (p q : Cut T) (d : T) :
    elen ((branch R p).obj d) + elen ((branch R q).obj d) ≤
      elen ((branch R (p+q)).obj d) + elen ((corner R q p).obj d) := by
  apply les_price (SharedCat.Slot.addLES p q _ R rfl d)
    (SharedCat.Slot.consLES q [p] R d)
    (fun n => HomologicalComplex.homologyMap
      ((SharedCat.Slot.shrink R (SharedCat.Slot.le_l p q _ rfl)).app d) n)
  intro n
  rw [← HomologicalComplex.homologyMap_comp,SharedCat.Slot.expand_shrink]

#print axioms branch_price

end Harbater.Slot
