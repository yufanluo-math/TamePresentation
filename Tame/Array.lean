module
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Algebra.Group.Pi.Basic

@[expose] public section

/-!
The two independent coordinate systems of Section 6. X is the input
letter, Z the (additively labelled) output, R the fibre index. A indexes
arrays and Y indexes their positions. A single Y is reused in every array.
-/

namespace Tame.Array
variable {X Z R A Y : Type*}

abbrev Body (X Z A Y : Type*) := ((A × Y) → X × Z) × (A → Y)
abbrev Full (X Z A Y : Type*) := Body X Z A Y × Y
abbrev Main (Z A Y : Type*) := ((A × Y) → Z) × (A → Y)
abbrev Side (R Z A Y : Type*) := (A × Y) → R × Z

def before (q : X → Z) (p : Body X Z A Y) : Main Z A Y :=
  (fun i => q (p.1 i).1, p.2)

variable [DecidableEq Y]

def after (q : X → Z) (p : Full X Z A Y) : Main Z A Y × Y :=
  ((fun i => if i.2 = p.2 then (p.1.1 i).2 else q (p.1.1 i).1, p.1.2), p.2)

section
variable [AddCommGroup Z] (e : X ≃ Z × R)

/-- Two invertible encodings with exactly the same second coordinate. -/
def ordinary : X × Z ≃ Z × R × Z where
  toFun x := ((e x.1).1, (e x.1).2, x.2 + (e x.1).1)
  invFun x := (e.symm (x.1,x.2.1), x.2.2 - x.1)
  left_inv x := by
    simp
    exact Prod.ext (e.symm_apply_apply x.1) rfl
  right_inv x := by simp

def selected : X × Z ≃ Z × R × Z where
  toFun x := (x.2, (e x.1).2, x.2 + (e x.1).1)
  invFun x := (e.symm (x.2.2 - x.1,x.2.1), x.1)
  left_inv x := by
    simp
    exact Prod.ext (e.symm_apply_apply x.1) rfl
  right_inv x := by simp

def extra (p : Body X Z A Y) : Side R Z A Y :=
  fun i => ((e (p.1 i).1).2, (p.1 i).2 + (e (p.1 i).1).1)

def bodyCoords : Body X Z A Y ≃ Main Z A Y × Side R Z A Y where
  toFun p := (before (fun x => (e x).1) p, extra e p)
  invFun r := (fun i => (ordinary e).symm (r.1.1 i,r.2 i),r.1.2)
  left_inv p := Prod.ext (funext fun i => (ordinary e).symm_apply_apply (p.1 i)) rfl
  right_inv r := by
    refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (funext fun i => ?_)
    · exact congrArg Prod.fst ((ordinary e).apply_symm_apply (r.1.1 i,r.2 i))
    · exact congrArg Prod.snd ((ordinary e).apply_symm_apply (r.1.1 i,r.2 i))

def slot (y k : Y) := if k = y then selected e else ordinary e

theorem slot_apply (y k : Y) (x : X × Z) :
    slot e y k x =
      (if k = y then x.2 else (e x.1).1, (e x.1).2, x.2 + (e x.1).1) := by
  unfold slot
  split <;> rfl

def fullCoords : Full X Z A Y ≃ (Main Z A Y × Y) × Side R Z A Y where
  toFun p := (after (fun x => (e x).1) p, extra e p.1)
  invFun r := ((fun i => (slot e r.1.2 i.2).symm (r.1.1.1 i,r.2 i),r.1.1.2),r.1.2)
  left_inv p := by
    refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) rfl
    have h := (slot e p.2 i.2).symm_apply_apply (p.1.1 i)
    rw [slot_apply] at h
    exact h
  right_inv r := by
    have h (i : A × Y) := (slot e r.1.2 i.2).apply_symm_apply (r.1.1.1 i,r.2 i)
    simp only [slot_apply] at h
    exact Prod.ext (Prod.ext (Prod.ext (funext fun i => congrArg Prod.fst (h i)) rfl) rfl)
      (funext fun i => congrArg Prod.snd (h i))

end

/-- Change just one position, in one of the arrays. -/
def gate (a : A) [DecidableEq A] (e : Equiv.Perm X) : Equiv.Perm (Full X Z A Y) where
  toFun p := ((fun i => (if i = (a,p.2) then e (p.1.1 i).1 else (p.1.1 i).1, (p.1.1 i).2),
    p.1.2), p.2)
  invFun p := ((fun i => (if i = (a,p.2) then e.symm (p.1.1 i).1 else (p.1.1 i).1, (p.1.1 i).2),
    p.1.2), p.2)
  left_inv p := by
    refine Prod.ext (Prod.ext (funext fun i => Prod.ext ?_ rfl) rfl) rfl
    by_cases h : i = (a,p.2) <;> simp [h]
  right_inv p := by
    refine Prod.ext (Prod.ext (funext fun i => Prod.ext ?_ rfl) rfl) rfl
    by_cases h : i = (a,p.2) <;> simp [h]

variable [DecidableEq A]

theorem gate_after (a : A) (e : Equiv.Perm X) (q : X → Z) (p : Full X Z A Y) :
    after q (gate a e p) = after q p := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) rfl
  by_cases h : i = (a,p.2)
  · subst i
    simp [after, gate]
  · simp [after, gate, h]

theorem gate_before (a : A) (e : Equiv.Perm X) (q : X → Z) (he : ∀ x, q (e x) = q x)
    (p : Full X Z A Y) : before q (gate a e p).1 = before q p.1 := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases h : i = (a,p.2) <;> simp [before, gate, h, he]

theorem gate_mul (a : A) (e f : Equiv.Perm X) (p : Full X Z A Y) :
    gate a f (gate a e p) = gate a (e.trans f) p := by
  refine Prod.ext (Prod.ext (funext fun i => Prod.ext ?_ rfl) rfl) rfl
  by_cases h : i = (a,p.2) <;> simp [gate, h]

end Tame.Array
