module
public import Harbater.Palette

@[expose] public noncomputable section
namespace Harbater.Window
open Tame Real
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.SharedCat BSD.P2
open scoped Classical Cut
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

variable {E : Level} {n : ℕ} {S : Support} {i j : Bool}

open _root_.CategoryTheory CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
variable {D : Type*} [Category* D] [Abelian D] {R : ChDiagram Board D}

def half : Cut ℝ := ⟨1/2,by norm_num⟩
def halve (a : Cut ℝ) : Cut ℝ := ⟨a.val/2,div_nonneg a.prop (by norm_num)⟩
def archFee (n : ℕ) : Cut ℝ := ⟨4 * gain n false,mul_nonneg (by norm_num) (gain_pos n false).le⟩

def startDepth (n : ℕ) : Cut ℝ :=
  ⟨16*(8+(archFee n).val),mul_nonneg (by norm_num) (add_nonneg (by norm_num) (archFee n).prop)⟩

def pinOn (i : Bool) (w : Place E) := bar i (point w)

lemma split_well (hn : 0 < n) (S : Support) (j : Bool) (w : IPlace E) :
    bar j (well S hn) (rootFee n) = bar j (except S hn (.infinite w)) (rootFee n) +
      pinOn j (.infinite w) (archFee n) := by
  unfold pinOn bar
  simp only [AddMonoidHom.comp_apply,← map_add]
  congr 1
  apply Subtype.ext
  change gain n false • fund S n = gain n false • omitAt E (fund S n) (.infinite w) +
    pt (.infinite w) (4 * gain n false)
  rw [omitAt,inf_value,smul_sub,pt_smul,mul_comm _ (4:ℝ),sub_add_cancel]

lemma apart_own (hn : 0 < n) (S : Support) (w : Place E) (x y : Cut ℝ) :
    apart (bars (except S hn w) x).val (bars (point w) y).val := by
  apply pin_apart ((omit_pin (fund_pin S n) w).smul x.val)
    ((omit_level (fund_level S n E) w).smul x.val) (pt_level w y.val)
  intro v
  rw [Pole.down_smul,omit_value,pt_down]
  split <;> simp

lemma step_guard (hn : 0 < n) (hij : i ≠ j) (f : Good R) (g : E.G)
    (w : IPlace E) {a : Cut ℝ} (ha : startDepth n ≤ a) :
    IsGuard R [pinOn j (.infinite w) (a+a) + pinOn j (.infinite w) (archFee n),
      strip i j n g half] (pinOn i (.infinite (g⁻¹ • w)) (halve a)) := by
  rw [← map_add]
  let d := fleck g half
  let k := archFee n
  let u := a+a+k
  have hd : Below d.val (1/2) := by
    intro l; unfold d; rw [fleck_val]; split
    · exact le_rfl
    · norm_num
  have hs (l) : d.val l ≠ 0 → l = g := by
    unfold d
    rw [fleck_val]
    by_contra! h
    exact h.1 (ite_eq_right h.2)
  have G := pin_double (a := a.val) hn d.prop hd hs (g⁻¹ • w) k.prop ha
  rw [Place.smul_infinite,smul_inv_smul, two_mul] at G
  apply IsGuard.perm _ (.swap ..)
  apply f.guard
  change FrameRule (seamCut i j (tint n d)) (unaryCut j (bars (point (.infinite w)) u))
    (unaryCut i (bars (point (.infinite (g⁻¹ • w))) (halve a)))
  rw [← seamCut_rev j i (tint n d)]
  exact .costPin hij.symm ((Seam.costPin_pole ..).mpr
    ⟨pt_nn (.infinite w) u.prop,pt_pin (.infinite w) u.val,G⟩)

lemma boost (hn : 0 < n) (adm : Funded E S n) (hij : i ≠ j)
    (f : Good R) (w : IPlace E) {a : Cut ℝ} (ha : startDepth n ≤ a)
    {X : Subobject ((H0 R).obj unitBox)}
    (hx : ∀ g : E.G, X ≤ incImage (H0 R) unitBox (strip i j n g half) ⊔
      incImage (H0 R) unitBox (pinOn i (.infinite (g⁻¹ • w)) (halve a))) :
    X ≤ incImage (H0 R) unitBox (pinOn j (.infinite w) (a+a)) := by
  have hs : 1 < (tint n (solid E half)).val.mu := by
    rw [tint_mass E hn]; change (1:ℝ) < 1/2*4; norm_num
  have sh := paint_one hij n (solid E half)
  have su := paint_right hij n (solid E half) (bars (point (.infinite w)) (archFee n))
  apply FM.le_iff.mpr
  intro x h
  exact Slot.leap (R := R) (d := unitBox) (p := pinOn j (.infinite w) (a+a))
    (v := bar j (well S hn) (rootFee n)) (b := ribbon i j n E half)
    (u := pinOn j (.infinite w) (archFee n)) (w := bar j (except S hn (.infinite w)) (rootFee n))
    (P := fun g : E.G => strip i j n g half)
    (l := fun g : E.G => pinOn i (.infinite (g⁻¹ • w)) (halve a)) (x := x)
    (strip_pair hn adm hij f half)
    (strip_guard hn adm hij f half (by change (1:ℝ)/2 ≤ 1; norm_num))
    _ (ribbon_eq i j n E half) (f.single sh).ge
    (SlotNonneg.perm (f.contact su).ge (.swap ..)) (split_well hn S j w)
    (f.cr j (p := bars (except S hn (.infinite w)) (rootFee n))
      (q := bars (point (.infinite w)) (a+a)) (apart_own hn S _ _ _))
    (remote _ hij hs f w (a+a)) (fun g _ => step_guard hn hij f g w ha)
    (fun g _ => FM.le_iff.mp (hx g) h)

#print axioms step_guard
#print axioms boost

end Harbater.Window
