module
public import Harbater.Matching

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


def faces (R : ChDiagram T C) (p q : Cut T) (d : T) :=
  biprod.lift ((part R (show p ≤ p+q from le_self_add)).app d)
    ((part R (show q ≤ p+q from le_add_self)).app d)

def difference (R : ChDiagram T C) (p q : Cut T) (d : T) :
    (branch R p).obj d ⊞ (branch R q).obj d ⟶ (corner R q p).obj d :=
  biprod.fst ≫ (nextMap R q p).app d - biprod.snd ≫ (lateral R p q).app d

/-- The order [q,p] means that the first restriction is by p. -/
theorem mayer_vietoris (hn : SlotNonneg R [p,q]) (d : T) :
    Mono (faces R p q d) ∧ ExactPair (faces R p q d) (difference R p q d) := by
  unfold faces difference
  refine ⟨?_,⟨?_,?_⟩⟩
  · apply (FM.mono_iff_injective _).mpr
    intro z z' e
    have h := sub_eq_zero.mpr e
    rw [← map_sub] at h
    apply sub_eq_zero.mp
    apply joint hn
    · simpa only [ap_biprod_lift,ap_fst_biPair,map_zero] using congrArg (ap biprod.fst) h
    · simpa only [ap_biprod_lift,ap_snd_biPair,map_zero] using congrArg (ap biprod.snd) h
  · rw [Preadditive.comp_sub,biprod.lift_fst_assoc,biprod.lift_snd_assoc,compare_at,sub_self]
  · apply (FM.exact_mk_iff ..).mpr
    intro z h
    rw [ap_sub,sub_eq_zero,ap_comp,ap_comp] at h
    obtain ⟨x,hx,hy⟩ := (match_iff ..).mp h
    exact ⟨x,by rw [ap_biprod_lift,hx,hy,biPair_eta]⟩

theorem guarded_image (h : IsGuard R [p,q] v) (d : T) :
    imageSubobject (biprod.map ((branch R p).map (backStep d v))
        ((branch R q).map (backStep d v))) ≤ imageSubobject (faces R p q d) := by
  apply FM.le_iff.mpr
  intro z hz
  obtain ⟨w,rfl⟩ := (mem_imageSubobject ..).mp hz
  obtain ⟨x,hx,hx'⟩ := splice (h.perm (.swap ..)) d (ap biprod.fst w)
  obtain ⟨y,hy,hy'⟩ := splice_one (d:=d) h (add_comm p q) (ap biprod.snd w)
  rw [mem_imageSubobject]
  refine ⟨x+y,?_⟩
  apply FM.biprod_ext
  · rw [faces,ap_biprod_lift,ap_fst_biPair,map_add,hx,hy',add_zero,
      ← ap_comp,← ap_comp,biprod.map_fst]
  · rw [faces,ap_biprod_lift,ap_snd_biPair,map_add,hx',hy,zero_add,
      ← ap_comp,← ap_comp,biprod.map_snd]

#print axioms mayer_vietoris
#print axioms guarded_image

end Harbater.Slot
