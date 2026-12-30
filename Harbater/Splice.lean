module
public import Harbater.Branches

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

variable {ι : Type*} {P : ι → Cut T}

lemma single_le {s : Finset ι} {i : ι} (hi : i ∈ s) :
    P i ≤ ∑ j ∈ s, P j := by
  classical
  conv_rhs => rw [← Finset.add_sum_erase _ _ hi]
  exact le_self_add

lemma joint_sum (h : ∀ (i : ι) (s : Finset ι), i ∉ s →
    SlotNonneg R [P i,∑ j ∈ s, P j]) (s : Finset ι)
    {b : Cut T} (hb : b = ∑ i ∈ s, P i) (x : El ((branch R b).obj d))
    (hx : ∀ i ∈ s, ∀ l : P i ≤ b, ap ((part R l).app d) x = 0) : x = 0 := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty =>
    rw [Finset.sum_empty] at hb
    subst b
    have z : SlotAcyclic R [0] := SlotAcyclic.zero
    exact (FM.isZero_iff _).mp (z d 0).isZero_homology x
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hb
    subst b
    apply joint (h i s hi) (hx i (Finset.mem_insert_self ..) _)
    apply ih rfl
    intro j hj l
    rw [← ap_comp,part_part]
    exact hx j (Finset.mem_insert_of_mem hj) _

lemma splice_one {a b c : Cut T} (h : IsGuard R [c,a] v)
    (e : b = a+c) (x : El ((branch R a).obj (d-v.val))) :
    ∃ z : El ((branch R b).obj d),
      (∀ l : a ≤ b, ap ((part R l).app d) z = ap ((branch R a).map (backStep d v)) x) ∧
      (∀ l : c ≤ b, ap ((part R l).app d) z = 0) := by
  subst b
  obtain ⟨z,h₁,h₂⟩ := splice h d x
  exact ⟨z,fun _ => h₁,fun _ => h₂⟩

lemma splice_sum (h : ∀ (i : ι) (s : Finset ι), i ∉ s →
    IsGuard R [∑ j ∈ s, P j,P i] v) (s : Finset ι) {b : Cut T} (hb : b = ∑ i ∈ s, P i)
    (x : ∀ i, El ((branch R (P i)).obj (d-v.val))) :
    ∃ z : El ((branch R b).obj d),
      ∀ i ∈ s, ∀ l : P i ≤ b, ap ((part R l).app d) z =
        ap ((branch R (P i)).map (backStep d v)) (x i) := by
  classical
  have H := fun i (hi : i ∈ s) => splice_one (h i (s.erase i) (Finset.notMem_erase _ _))
    (hb.trans (Finset.add_sum_erase _ P hi).symm) (x i)
  choose! z hz₁ hz₂ using H
  refine ⟨∑ i ∈ s, z i,?_⟩
  intro i hi l
  rw [map_sum,Finset.sum_eq_single_of_mem i hi]
  · exact hz₁ _ hi l
  intro j hj hji
  have m : (∑ k ∈ s.erase j, P k) ≤ b := by
    rw [hb,← Finset.add_sum_erase s P hj]
    exact le_add_self
  have u : P i ≤ ∑ k ∈ s.erase j, P k :=
    single_le (Finset.mem_erase.mpr ⟨Ne.symm hji,hi⟩)
  rw [← part_part R u m,ap_comp,hz₂ _ hj,map_zero]

/-- A prescribed thickness on all colours lifts to the full seam after a common guard. -/
lemma patch {a : Cut T}
    (h : ∀ (i : ι) (s : Finset ι), i ∉ s → SlotNonneg R [P i,∑ j ∈ s, P j])
    (g : ∀ (i : ι) (s : Finset ι), i ∉ s → IsGuard R [∑ j ∈ s, P j,P i] v)
    (s : Finset ι) {b : Cut T} (hb : b = ∑ i ∈ s, P i) (he : d+v.val=e) (f : d ⟶ e)
    (x : El ((branch R b).obj d))
    (hx : ∀ i ∈ s, ∀ l : P i ≤ b, ap ((part R l).app d) x ∈ incImage (branch R (P i)) d a) :
    ap ((branch R b).map f) x ∈ incImage (branch R b) e a := by
  classical
  have xy : d-a.val = e-a.val-v.val := by rw [← he]; abel
  have y (i) (hi : i ∈ s) : ∃ z : El ((branch R (P i)).obj (e-a.val-v.val)),
      ∀ l : P i ≤ b, ap ((branch R (P i)).map
        (eqToHom xy.symm ≫ backStep d a)) z = ap ((part R l).app d) x := by
    have w := hx i hi ((single_le (P := P) hi).trans hb.ge)
    rw [incImage_eq,mem_imageSubobject] at w
    obtain ⟨w,hw⟩ := w
    refine ⟨ap ((branch R (P i)).map (eqToHom xy)) w,fun _ => ?_⟩
    rw [← ap_comp,← Functor.map_comp,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp,hw]
  choose! Y hY using y
  obtain ⟨z,hz⟩ := splice_sum g s hb Y
  rw [incImage_eq,mem_imageSubobject]
  refine ⟨z,sub_eq_zero.mp ?_⟩
  apply joint_sum h s hb
  intro i hi l
  rw [map_sub,← ap_comp,← ap_comp,(part R l).naturality,(part R l).naturality,
    ap_comp,ap_comp,hz i hi,← hY i hi l,← ap_comp,← ap_comp,
    ← Functor.map_comp,← Functor.map_comp]
  have hh : backStep (e-a.val) v ≫ backStep e a =
      (eqToHom xy.symm ≫ backStep d a) ≫ f := Subsingleton.elim ..
  rw [hh,sub_self]

#print axioms patch

end Harbater.Slot
