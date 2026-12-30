module
public import Harbater.Dimensions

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

def solid (E : Level) : Cut ℝ →+ Paint E where
  toFun a := ⟨fun _ => a.val,fun _ => a.prop⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def fleck (g : E.G) : Cut ℝ →+ Paint E where
  toFun a := ⟨fun l => if l = g then a.val else 0,by
    intro l; change 0 ≤ (if l = g then a.val else 0); split <;> [exact a.prop;exact le_rfl]⟩
  map_zero' := by ext; simp
  map_add' x y := by
    apply Subtype.ext
    funext l
    change (if l = g then x.val + y.val else (0:ℝ)) =
      (if l = g then x.val else 0) + (if l = g then y.val else 0)
    split <;> simp

def palette (s : Finset E.G) (r : Cut ℝ) : Paint E := ∑ g ∈ s, fleck g r

def strip (i j : Bool) (n : ℕ) (g : E.G) : Cut ℝ →+ Cut Board :=
  (paint i j n).comp (fleck g)

def ribbon (i j : Bool) (n : ℕ) (E : Level) : Cut ℝ →+ Cut Board :=
  (paint i j n).comp (solid E)

lemma fleck_val (g l : E.G) (r : Cut ℝ) : (fleck g r).val l = if l = g then r.val else 0 := rfl

lemma palette_val (s : Finset E.G) (r : Cut ℝ) (l : E.G) :
    (palette s r).val l = if l ∈ s then r.val else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [palette]
  | @insert g s h ih =>
    rw [palette,Finset.sum_insert h]
    change (fleck g r).val l + (palette s r).val l = _
    rw [fleck_val,ih]
    by_cases e : l = g
    · subst l; simp [h]
    · simp [e]

lemma palette_full (r : Cut ℝ) :
    palette (Finset.univ : Finset E.G) r = solid E r := by
  apply Subtype.ext
  funext l
  rw [palette_val,ite_eq_left (Finset.mem_univ _)]
  rfl

lemma strips (i j : Bool) (n : ℕ) (s : Finset E.G) (r : Cut ℝ) :
    (∑ g ∈ s, strip i j n g r) = paint i j n (palette s r) :=
  (map_sum (paint i j n) _ _).symm

lemma ribbon_eq (i j : Bool) (n : ℕ) (E : Level) (r : Cut ℝ) :
    ribbon i j n E r = ∑ g : E.G, strip i j n g r := by
  rw [strips,palette_full]; rfl

lemma ribbon_val (i j : Bool) (n : ℕ) (E : Level) (r : Cut ℝ) :
    (ribbon i j n E r).val = Twist.pair i j (r.val • ink E n 1) := by
  change Twist.pair i j (ink E n (solid E r).val) = _
  rw [show (solid E r).val = r.val • (1:E.G → ℝ) from by ext g; simp [solid],map_smul]

lemma tint_mass (E : Level) (hn : 0 < n) (r : Cut ℝ) :
    (tint n (solid E r)).val.mu = r.val * 4 := by
  change (ink E n (solid E r).val).mu = _
  rw [show (solid E r).val = r.val • (1:E.G → ℝ) from by ext g; simp [solid],map_smul]
  simp only [Seam.toProfile_smul,Profile.mu_smul,mu E n hn]

lemma two_strip (g : E.G) (s : Finset E.G) (h : g ∉ s) (r : Cut ℝ) :
    Two (fleck g r).val (palette s r).val := by
  intro l; rw [fleck_val,palette_val]
  by_cases e : l = g
  · subst l; exact .inr (ite_eq_right h)
  exact .inl (ite_eq_right e)

lemma below_strip (g : E.G) (s : Finset E.G) (h : g ∉ s) (r : Cut ℝ) :
    Below ((fleck g r).val + (palette s r).val) r.val := by
  intro l; rw [Pi.add_apply,fleck_val,palette_val]
  by_cases e : l = g
  · subst l; simp [h]
  simp only [ite_eq_right e,zero_add]
  split <;> [exact le_rfl; exact r.prop]

lemma strip_pair (hn : 0 < n) (adm : Funded E S n) (hij : i ≠ j) (f : Good R)
    (r : Cut ℝ) (g : E.G) (s : Finset E.G) (h : g ∉ s) :
    SlotNonneg R [strip i j n g r,∑ l ∈ s,strip i j n l r] := by
  rw [strips]
  exact (f.pair (left_rule hn adm hij (two_strip g s h r) (r := r)
    (below_strip g s h r))).ge

def rootFee (n : ℕ) : Cut ℝ := ⟨gain n false,(gain_pos _ _).le⟩

lemma strip_guard (hn : 0 < n) (adm : Funded E S n) (hij : i ≠ j) (f : Good R)
    (r : Cut ℝ) (hr : r ≤ 1) (g : E.G) (s : Finset E.G) (h : g ∉ s) :
    IsGuard R [∑ l ∈ s,strip i j n l r, strip i j n g r] (bar j (well S hn) (rootFee n)) := by
  rw [strips]
  have b : Below ((fleck g r).val + (palette s r).val) 1 :=
    fun l => (below_strip g s h r l).trans hr
  have u := (guard hn adm (two_strip g s h r) (fleck g r).prop
    (palette s r).prop zero_le_one b false).guards
  rw [one_mul] at u
  exact (f.guard (protect_right (V := bars (well S hn) (rootFee n)) hij
    (two_strip g s h r) u)).perm (.swap ..)

#print axioms strip_pair
#print axioms strip_guard

end Harbater.Window
