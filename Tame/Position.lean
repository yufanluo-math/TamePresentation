module
public import Tame.Clock
public import Tame.PairGate
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! One position: a labelled regular/fixed point, a cyclic pad and a fair bit. -/

namespace Tame.Table
open Tame.Dyadic Wreath
noncomputable section
open scoped Classical

variable (t : Table) (d : Shape) (k : ℕ)

abbrev Pad (k : ℕ) := ZMod (2^k)
abbrev Raw := Option (t.H × Mask t.H)
abbrev X := Space t.Γ d × Pad k × Bit
abbrev B := Label t.Γ d × Pad k × Bit

theorem code_exists : ∃ k : ℕ, Nonempty (t.Raw ↪ Pad k) ∧ Nat.card t.Λ ^ 2 + 1 < 2^k := by
  let := Fintype.ofFinite t.Raw
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt
    (max (Fintype.card t.Raw) (Nat.card t.Λ ^ 2 + 1)) (show (1 : ℕ) < 2 by decide)
  refine ⟨k, Function.Embedding.nonempty_of_card_le ?_, (le_max_right _ _).trans_lt hk⟩
  rw [← Nat.card_eq_fintype_card (α := Pad k), Nat.card_zmod]
  exact (le_max_left _ _).trans hk.le

variable {t d k}

def q (g : t.Γ) (x : t.X d k) : t.B d k := (read (entryPartition g) x.1,x.2)

def act (c : t.Γ) (l : Clock t.Γ) : Equiv.Perm (t.X d k) :=
  (perm c l).prodCongr (Equiv.refl _)

theorem act_mul (c e : t.Γ) (l m : Clock t.Γ) (x : t.X d k) :
    act e m (act c l x) = act (c*e) (l+m) x := by
  exact Prod.ext (translate_twice _ _ _ _ _) rfl

theorem q_act {c g : t.Γ} (hc : c ∈ entryPartition g) (l : Clock t.Γ) (x : t.X d k) :
    q g (act c l x) = q g x :=
  Prod.ext (read_translate _ hc l x.1) rfl

/-- The coordinate map retaining a common label for every branch. -/
def coordinates (g c : t.Γ) : t.X d k ≃ t.B d k × Index t.Γ d where
  toFun x := let y := numbering (entryPartition g) c x.1
             ((y.1,x.2),y.2)
  invFun x := ((numbering (entryPartition g) c).symm (x.1.1,x.2), x.1.2)
  left_inv x := by simp
  right_inv x := by simp

theorem coordinates_fst {g c : t.Γ} (hc : c ∈ entryPartition g) (x : t.X d k) :
    (coordinates g c x).1 = q g x :=
  Prod.ext (numbering_fst hc x.1) rfl

theorem ratio_label (g : t.Γ) {i j : t.I} (h : g i = g j) (x : t.X d k) :
    let v := value x.1
    let y := label (q g x).1
    y i * (y j)⁻¹ = v i * (v j)⁻¹ := by
  have h' := ratio_fixed (x := value x.1) h (read_class (entryPartition g) x.1)
  rw [mul_inv_cancel_left] at h'
  exact h'

def descriptor (i j : t.I) (f : Mask t.H) (z : Space t.Γ d) : t.Raw :=
  if regular z then some (raw f (value z i) (value z j)) else none

def digit (i : t.I) (z : Space t.Γ d) : Bit :=
  if regular z then blink (value z i) else 0

theorem descriptor_act (i j : t.I) (f : Mask t.H) (u : t.J) (z : Space t.Γ d) :
    descriptor i j f (translate (t.gate i j f u) 0 z) = descriptor i j f z := by
  by_cases h : regular z
  · simp only [descriptor, regular_translate, h, ite_true, translated_value _ _ z h,
      gate_invariant]
  · rw [fixed_translate _ _ z h]

theorem digit_act (i j : t.I) {f : Mask t.H} (hf : f 1 = 1) (u : t.J)
    (z : Space t.Γ d) (h : regular z) :
    digit i (translate (t.gate i j f u) 0 z) = digit i z + t.bit i j f u := by
  simp only [digit, regular_translate, h, ite_true, translated_value _ _ z h, gate_blink _ _ _ _ hf]

def ratioX (i j : t.I) (x : t.X d k) := value x.1 i * (value x.1 j)⁻¹

theorem digit_recover {i j : t.I} {f : Mask t.H} {x y : t.X d k}
    (hd : descriptor i j f x.1 = descriptor i j f y.1)
    (he : ratioX i j x = ratioX i j y) : digit i x.1 = digit i y.1 := by
  by_cases hx : regular x.1 <;> by_cases hy : regular y.1 <;>
    simp only [digit, descriptor, hx, hy, ↓reduceIte, Option.some.injEq,
      reduceCtorEq] at hd ⊢
  · exact congrArg blink (recover hd he)

end
end Tame.Table
