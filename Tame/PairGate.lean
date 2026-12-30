module
public import Tame.Table
public import Tame.Wreath

@[expose] public section

/-!
A column pair gives a balanced bit and a right translation of the regular
part. The final identity is the diagonal computation in Section 6.
-/

namespace Tame.Table
open SemidirectProduct Multiplicative Wreath Set
variable (t : Table)

abbrev Λ := Wreath t.H
abbrev Γ := t.I → t.Λ

def row : t.J →* t.Γ where
  toFun u i := enter (t.φ i u)
  map_one' := by funext i; simp [enter]
  map_mul' u v := by funext i; simp [enter]

theorem row_partition (u v : t.J) (h : ∀ x, ‖t.ι (u x)‖ = ‖t.ι (v x)‖) :
    entryPartition (t.row u)⁻¹ = entryPartition (t.row v)⁻¹ := by
  let ψ : t.I → (t.J →* t.Λ) := fun i => inr.comp (t.φ i)
  have hc (i j : t.I) : ψ i (u*v⁻¹) = ψ j (u*v⁻¹) :=
    congrArg inr (t.common u v h i j)
  have hh := entryPartition_mul_left ψ (u := v) hc
  rw [inv_mul_cancel_right] at hh
  exact hh

theorem row_width (u : t.J) : Nat.card (range (t.row u)⁻¹) ≤ t.m := by
  let f : t.H → t.Λ := fun x => (enter x)⁻¹
  have h : (t.row u)⁻¹ = f ∘ (fun i => t.φ i u) := rfl
  rw [h, Set.range_comp, Nat.card_coe_set_eq]
  exact (Set.ncard_image_le).trans (by rw [← Nat.card_coe_set_eq]; exact t.width u)

def ratio (i j : t.I) (u : t.J) : t.H := (t.φ i u)⁻¹ * t.φ j u

def bit (i j : t.I) (f : Mask t.H) (u : t.J) : Bit :=
  (f (t.ratio i j u)⁻¹).toAdd

theorem mask_exists {i j : t.I} (hne : i ≠ j) :
    ∃ f : Mask t.H, f 1 = 1 ∧ ∀ l : Bit,
      Nat.card t.J ≤ 3 * {u | t.bit i j f u = l}.ncard := by
  classical
  obtain ⟨S, _, hs, h1, h0⟩ := balanced_cut (t.φ i) (t.φ j) (t.distinct.ne hne)
  let f : Mask t.H := fun h => ofAdd (if h ∈ S then 1 else 0)
  have he (u : t.J) : t.bit i j f u = if diff (t.φ i) (t.φ j) u ∈ S then 1 else 0 := by
    simp [bit, f, ratio, diff]
    split <;> simp_all
  refine ⟨f, by simp [f, hs], fun l => ?_⟩
  have h01 : l = 0 ∨ l = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) l
  rcases h01 with rfl | rfl
  · convert h0 using 2
    congr 1
    ext u
    simp [he]
  · convert h1 using 2
    congr 1
    ext u
    simp [he]

variable (i j : t.I) (f : Mask t.H)
def key (u : t.J) : t.Λ := t.row u i * step f (t.ratio i j u)
def gate (u : t.J) : t.Γ := (t.row u)⁻¹ * (fun _ => t.key i j f u)

theorem gate_left (u : t.J) : t.gate i j f u i = step f (t.ratio i j u) := by
  change (t.row u i)⁻¹ * (t.row u i * _) = _
  rw [inv_mul_cancel_left]

theorem gate_right (u : t.J) : t.gate i j f u j = mate f (t.ratio i j u) := by
  change (inr (t.φ j u))⁻¹ * (inr (t.φ i u) * _) = _
  rw [← mul_assoc, ← map_inv, ← map_mul]
  simp only [mate, enter, ratio, mul_inv_rev, inv_inv, map_inv, map_mul]

theorem gate_invariant (u : t.J) (x : t.Γ) :
    raw f ((x * t.gate i j f u) i) ((x * t.gate i j f u) j) = raw f (x i) (x j) := by
  rw [Pi.mul_apply, Pi.mul_apply, gate_left, gate_right, raw_invariant]

theorem gate_blink (hf : f 1 = 1) (u : t.J) (x : t.Γ) :
    blink ((x * t.gate i j f u) i) = blink (x i) + t.bit i j f u := by
  rw [Pi.mul_apply, gate_left, blink_step hf]
  rfl

theorem diagonal (u σ : t.J) :
    (t.gate i j f u)⁻¹ * t.row σ ∈ entryPartition (t.row (u*σ))⁻¹ := by
  rw [gate, mul_inv_rev, inv_inv, mul_assoc, ← map_mul]
  intro k l h
  simp only [Pi.inv_apply, inv_inj] at h
  simp only [Pi.mul_apply, Pi.inv_apply, h]

end Tame.Table
