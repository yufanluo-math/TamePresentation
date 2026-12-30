module
public import Harbater.Corner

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
variable {u w : Cut T} {ι : Type*} {P : ι → Cut T}

lemma cancel_common (hpw : CartSq H w p) (hm : CutMono H u)
    (h : v = w + u) (d : T) :
    pull (H.map (stepR d v)) (incImage H (d+v.val) (p+u)) = incImage H d p := by
  have he : d + w.val + u.val = d + v.val := by rw [h, add_assoc]; rfl
  let g : d+w.val ⟶ d+v.val := homOfLE
    ((le_add_of_nonneg_right u.property).trans_eq he)
  have : Mono (H.map g) := hm.at' he g
  rw [show stepR d v = stepR d w ≫ g from Subsingleton.elim ..,H.map_comp,pull_comp,
    ← Widen.push_inc _ he g,pull_push_of_mono,inc_pull hpw rfl]

lemma one_guard (h : IsGuard R [p,q] v) {x : El ((H0 R).obj d)}
    (hx : x ∈ incImage (H0 R) d q ⊔ incImage (H0 R) d v) :
    ap ((test R q).app d) x ∈ incImage (branch R q) d p := by
  have k : incImage (H0 R) d q ⊔ incImage (H0 R) d v ≤
      pull ((test R q).app d) (incImage (branch R q) d p) := by
    rw [← push_le_iff_le_pull,push_sup]
    apply sup_le
    · rw [← ker_test,← pull_bot]
      exact (push_pull_le ..).trans bot_le
    exact (incImage_push (test R q) d v).trans (h.image_cons d 0)
  exact (mem_pull ..).mp ((FM.le_iff.mp k) hx)

/-- A single amplification of depth at one point of the root axis. -/
lemma leap {l : ι → Cut T}
    (h : ∀ (i : ι) (s : Finset ι), i ∉ s → SlotNonneg R [P i,∑ j ∈ s, P j])
    (g : ∀ (i : ι) (s : Finset ι), i ∉ s → IsGuard R [∑ j ∈ s, P j,P i] v)
    (s : Finset ι) (hb : b = ∑ i ∈ s, P i)
    (hn : SlotNonneg R [b]) (hu : SlotNonneg R [u,b])
    (hv : v = w+u) (hw : SlotAcyclic R [w,p])
    (hz : IsZero ((branch R p).obj (d-b.val)))
    (hl : ∀ i ∈ s, IsGuard R [p+u,P i] (l i))
    {x : El ((H0 R).obj d)}
    (hx : ∀ i ∈ s, x ∈ incImage (H0 R) d (P i) ⊔ incImage (H0 R) d (l i)) :
    x ∈ incImage (H0 R) d p := by
  apply corner_vanish hz
  rw [← cancel_common (crt_cart hw hn) hu.cutMono_cons hv d,mem_pull]
  apply patch h g s hb rfl (stepR d v)
  intro i hi k
  rw [← ap_comp,test_part]
  exact one_guard (hl i hi) (hx i hi)

#print axioms leap

end Harbater.Slot
