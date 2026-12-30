module
public import Tame.Template
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

/-! Simultaneous recovery and independence of all symbols. -/

namespace Tame.Table
open Tame.Array Tame.Dyadic
noncomputable section
variable {t : Table} {d : Shape} {k : ℕ} {Z A Y : Type}
  (i j : t.I) (f : Mask t.H) (code : t.Raw ↪ Pad k)

abbrev Premise (t : Table) (d : Shape) (k : ℕ) (Z A Y : Type) := Body (t.X d k) Z A Y
abbrev Roll (t : Table) (d : Shape) (k : ℕ) (Z A Y : Type) := Full (t.X d k) Z A Y
abbrev Rest (t : Table) (d : Shape) (Z A Y : Type) :=
  A × Y → (Space t.Γ d × Bit) × Z

def pads (p : t.Premise d k Z A Y) : A × Y → Pad k :=
  fun l => padRead i j f code (p.1 l).1

def keyLetters (p : t.Premise d k Z A Y) := (fun l => (p.1 l).1.2, p.2)
def ratios (i j : t.I) (p : t.Premise d k Z A Y) := fun l => ratioX i j (p.1 l).1

def cells :
    (A × Y → t.X d k × Z) ≃ (A × Y → Pad k) × t.Rest d Z A Y where
  toFun x := (fun l => padRead i j f code (x l).1,
    fun l => (((x l).1.1,(x l).1.2.2),(x l).2))
  invFun x := fun l => ((padCoord i j f code).symm (x.1 l,(x.2 l).1),(x.2 l).2)
  left_inv x := by
    funext l
    exact Prod.ext ((padCoord i j f code).symm_apply_apply (x l).1) rfl
  right_inv x := by
    have h (l : A × Y) := (padCoord i j f code).apply_symm_apply (x.1 l,(x.2 l).1)
    exact Prod.ext (funext fun l => congrArg Prod.fst (h l))
      (funext fun l => Prod.ext (congrArg Prod.snd (h l)) rfl)

variable [Fintype Y] [AddCommGroup Y] [Module Bit Y]

def offset (i : t.I) (x : A × Y → t.X d k × Z) (a : A) : Y :=
  ∑ y : Y, visibleBit i (x (a,y)).1 • y

def symbols (i : t.I) (p : t.Premise d k Z A Y) : A → Y := p.2 + offset i p.1

/-- The pads and the entire symbol vector form the first coordinate.
This is stronger than the separate statements of uniformity. -/
def symbolCoords :
    t.Premise d k Z A Y ≃ ((A × Y → Pad k) × (A → Y)) × t.Rest d Z A Y where
  toFun p := ((pads i j f code p,symbols i p),(cells i j f code p.1).2)
  invFun x := let y := (cells i j f code).symm (x.1.1,x.2)
              (y, x.1.2 - offset i y)
  left_inv p := by
    have h : (cells i j f code).symm (pads i j f code p, (cells i j f code p.1).2) = p.1 :=
      (cells i j f code).symm_apply_apply p.1
    simp only [h, symbols, add_sub_cancel_right]
  right_inv x := by
    let y := (cells i j f code).symm (x.1.1,x.2)
    have h : cells i j f code y = (x.1.1,x.2) := Equiv.apply_symm_apply _ _
    have hl := congrArg Prod.fst h
    have hr := congrArg Prod.snd h
    refine Prod.ext (Prod.ext hl ?_) hr
    exact sub_add_cancel x.1.2 (offset i y)

theorem symbols_recover {p r : t.Premise d k Z A Y}
    (hd : pads i j f code p = pads i j f code r)
    (hr : ratios i j p = ratios i j r) (hw : keyLetters p = keyLetters r) :
    symbols i p = symbols i r := by
  obtain ⟨hh, ha⟩ := Prod.mk.inj hw
  rw [symbols, symbols, ha]
  congr 1
  funext a
  apply Finset.sum_congr rfl
  intro y _
  exact congrArg (fun b : Bit => b • y) (bit_recovery i j f code (congrFun hd (a,y))
    (congrFun hr (a,y)) (congrFun hh (a,y)))

end
end Tame.Table
