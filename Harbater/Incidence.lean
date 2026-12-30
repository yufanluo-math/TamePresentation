module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Hits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CutCalc
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact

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

lemma inc_zero (F : T ⥤ C) (d) : incImage F d 0 = ⊤ := by
  rw [incImage_eq, image_eq_top_iff]
  have h : IsIso (backStep d (0 : Cut T)) := (eqToIso (by simp : d - (0 : Cut T).val = d)).isIso_hom
  infer_instance

lemma inc_pull (sq : CartSq H p q) (he : d + p.val = e) (f : d ⟶ e) :
    pull (H.map f) (incImage H e q) = incImage H d q := by
  let l := homOfLE (sub_le_sub_right f.le q.val)
  have h : d - q.val + p.val = e - q.val := by rw [← he]; abel
  have S := sq.at' h (sub_add_cancel _ _) (sub_add_cancel _ _) l
    (backStep d q) (backStep e q) f
  rw [incImage, ← push_pull_of_isPullback S, pull_top]
  rfl

lemma inc_meet (sq : CartSq H p q) (d : T) :
    incImage H d p ⊓ incImage H d q = incImage H d (p+q) := by
  let f := backStep d p
  rw [show incImage H d p = push (H.map f) ⊤ from rfl, ← push_inf_pull, top_inf_eq,
    inc_pull sq (sub_add_cancel ..), Widen.push_inc _ (sub_add_cancel ..), add_comm]

lemma inc_shared (sq : CartSq H p q) (b : Cut T) (d : T) [Mono (H.map (backStep d b))] :
    incImage H d (p+b) ⊓ incImage H d (q+b) = incImage H d (p+q+b) := by
  rw [← Widen.push_inc H (sub_add_cancel ..) (backStep d b),
    ← Widen.push_inc H (sub_add_cancel ..) (backStep d b),
    ← push_inf, inc_meet sq, Widen.push_inc _ (sub_add_cancel ..)]

lemma inc_guard (h : IsGuard R [p,q] v) (b : Cut T) (d : T)
    (hz : IsZero ((R.obj (d-b.val-p.val-q.val)).homology 1)) :
    incImage (H0 R) d (v+b) ≤ incImage (H0 R) d (p+b) ⊔ incImage (H0 R) d (q+b) := by
  have l := push_mono ((cohom R 0).map (backStep d b)) (h.incidence _ 0 hz)
  rw [push_sup,Widen.push_inc _ (sub_add_cancel ..), Widen.push_inc _ (sub_add_cancel ..),
    Widen.push_inc _ (sub_add_cancel ..)] at l
  exact l

lemma crt_cart (h : SlotAcyclic R [p,q]) (hn : SlotNonneg R ps) :
    CartSq (H0 (KSlot R ps)) p q := by
  apply SlotNonneg.cartSq _ hn
  apply SlotAcyclic.nonneg
  have h' : SlotAcyclic R ([p,q] ++ ps) := h.subperm (List.sublist_append_left _ _).subperm
  intro x i
  exact (exactAt_iff_of_quasiIsoAt ((KSlot.append R [p,q] ps).app x).hom i).mp (h' x i)

lemma crt_guard_mono (h : SlotAcyclic R [p,q]) (hn : SlotNonneg R ps)
    (hg : IsGuard R ps q) (he : d + p.val = e) (f : d ⟶ e) :
    Mono ((H0 (KSlot R ps)).map f) := by
  have S := (crt_cart h hn).at' he (rfl : d + q.val = d + q.val) rfl f
    (stepR d q) (stepR _ q) (homOfLE (by rw [← he]; exact add_le_add_left (le_add_of_nonneg_right p.prop) _))
  constructor
  intro Z a b hab
  have t : (H0 (KSlot R ps)).map (stepR d q) = 0 := hg d 0
  exact S.hom_ext hab (by rw [t,comp_zero,comp_zero])

#print axioms inc_guard
#print axioms crt_guard_mono

end Harbater.Slot
