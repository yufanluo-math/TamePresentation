module
public import Harbater.Exclude
public import Harbater.Leg

@[expose] public noncomputable section
namespace Harbater.Window
open OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open BSD BSD.SharedCat BSD.P2
open scoped Classical Cut ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts

open Log P3 P3.CoeffMod Realization Box Rect Subobject
open Probe Probe.Stone PairSheet
variable {R : Realization} {k : Bool ↪ ℝ} {m : ℕ} [NeZero m]
  {D : Pole × Pole} {U : R.sat.C}
open Tame
variable [R.World] {E : Level} {i j : Bool} {n : ℕ}
variable {S : Support} {V : Cut Pole} {b c d : Paint E} {p t : Cut ℝ}

-- Specializations of the sum identities in BSD.P2.Box.Slices.
lemma val_poles {α : Type*} (s : Finset α) (f : α → Cut Pole) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (⟨⟨Subtype.val,rfl⟩,fun _ _ => rfl⟩ : Cut Pole →+ Pole) f s

lemma apart_poles {α : Type*} (K : Cut Pole) (s : Finset α) (f : α → Cut Pole)
    (h : ∀ i ∈ s, apart K.val (f i).val) : apart K.val (∑ i ∈ s, f i).val := by
  rw [Pole.apart_mul,val_poles,Finset.mul_sum]
  exact Finset.sum_eq_zero fun i hi => Pole.apart_mul.mp (h i hi)

def atom (V : Cut Pole) (w : Place E) : Cut Pole :=
  ⟨pt w (V.val.down E w),pt_nn w (Pole.down_nonneg V.prop w)⟩

def feet (V : Cut Pole) (E : Level) := (V.val.downFinsupp E).support

lemma feet_iff (V : Cut Pole) (w : Place E) :
    w ∈ feet V E ↔ V.val.down E w ≠ 0 := Finsupp.mem_support_iff

lemma sum_atoms (hp : V.val.IsPin) (hl : V.val.AtLevel E) :
    (∑ w ∈ feet V E, atom V w) = V := by
  apply Subtype.ext
  rw [val_poles]
  exact hl.pin_eq_ofPlaces.symm.trans hp.pin_eq

lemma remove_atom (hp : V.val.IsPin) (hl : V.val.AtLevel E)
    {w : Place E} (hw : w ∈ feet V E) :
    (∑ v ∈ (feet V E).erase w, atom V v).val = omitAt E V.val w := by
  have he := (Finset.sum_erase_add _ (atom V) hw).trans (sum_atoms hp hl)
  exact eq_sub_of_add_eq (congrArg Subtype.val he)

lemma atom_apart {w v : Place E} (h : w ≠ v) (V : Cut Pole) (x : Cut ℝ) :
    apart (bars (atom V w) x).val (bars (atom V v) x).val := by
  change apart (x.val • pt w _) (x.val • pt v _)
  rw [pt_smul,pt_smul]
  apply pin_apart (pt_pin _ _) (pt_level _ _) (pt_level _ _)
  intro l
  rw [pt_down,pt_down]
  by_cases he : l = w
  · subst l; exact .inr (ite_eq_right h)
  · exact .inl (ite_eq_right he)

lemma bars_sum {ι : Type*} (s : Finset ι) (L : ι → Cut Pole) (x : Cut ℝ) :
    ∑ l ∈ s, bars (L l) x = bars (∑ l ∈ s, L l) x := by
  apply Subtype.ext
  rw [val_poles]
  change (∑ l ∈ s, x.val • (L l).val) = x.val • (∑ l ∈ s, L l).val
  rw [val_poles,Finset.smul_sum]

lemma atom_cart {C : Type*} [Category* C] [Abelian C] {A : ChDiagram Board C}
    (f : Good A) {p q : Cut Board} (hn : SlotNonneg A [p,q]) (i : Bool) (V : Cut Pole)
    (x : Cut ℝ) (w : Place E) (s : Finset (Place E)) (h : w ∉ s) :
    CartSq (Slot.corner A p q) (bar i (atom V w) x) (∑ l ∈ s, bar i (atom V l) x) := by
  simp only [bar,AddMonoidHom.comp_apply,← map_sum]
  apply Slot.crt_cart _ hn
  apply f.cr
  apply apart_poles
  exact fun l hl => atom_apart (w := w) (v := l) (fun e => h (e.symm ▸ hl)) V x

#print axioms atom_cart

lemma atom_rest {W : Place E → Cut Pole} (full : ∀ w, W w + atom V w = V)
    (hp : V.val.IsPin) (hl : V.val.AtLevel E)
    {w : Place E} (hw : w ∈ feet V E) :
    ∑ v ∈ (feet V E).erase w, atom V v = W w := by
  apply add_right_cancel (b := atom V w)
  rw [Finset.sum_erase_add _ _ hw,sum_atoms hp hl,full]

lemma kill_atoms {C : Type*} [Category* C] [Abelian C] {A : ChDiagram Board C}
    (f : Good A) {p q : Cut Board} (hn : SlotNonneg A [p,q])
    {d : Board} {z : Subobject ((Slot.corner A p q).obj d)} {u : Cut Board}
    {W : Place E → Cut Pole} (full : ∀ w, W w + atom V w = V)
    (hp : V.val.IsPin) (hl : V.val.AtLevel E) (he : (feet V E).Nonempty)
    (i : Bool) (x : Cut ℝ)
    (h : ∀ w ∈ feet V E, Slot.Killed (H := Slot.corner A p q) z (u + bar i (W w) x)) :
    Slot.Killed (H := Slot.corner A p q) z u := by
  apply Slot.Killed.remove_all (fun w : Place E => bar i (atom V w) x) (feet V E)
    (atom_cart f hn i V x) he
  intro w hw
  simp only [bar,AddMonoidHom.comp_apply,← map_sum,bars_sum,atom_rest full hp hl hw]
  exact h w hw

lemma split_well_atom (S : Support) (hn : 0 < n) (w : Place E) :
    except S hn w + atom (well S hn) w = well S hn := by
  apply Subtype.ext
  exact sub_add_cancel _ _

#print axioms kill_atoms

end Harbater.Window
