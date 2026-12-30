module
public import Tame.Rows
public import Tame.Compactness
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

/-! A common class of crossed homomorphisms and its orbit labels.
The coefficient group may be nonabelian. -/
@[expose] public section
noncomputable section
namespace Harbater
open Tame Function Real

variable {G A P : Type} [Group G] [Group A]
  {W : P → Type} [∀ p, MulAction G (W p)]

/-- The selected points are a transversal for the orbits. -/
structure PointData (G : Type) [Group G] {P : Type} (W : P → Type)
    [∀ p, MulAction G (W p)] [Finite G] (slots : P → ℕ) where
  base : (p : P) → W p
  cover : ∀ p w, ∃ g : G, g • base p = w
  small : ∀ p, Group.rank (MulAction.stabilizer G (base p)) ≤ slots p

/-- All the information about a fixed class subsequently used by the arithmetic argument. -/
structure Labels (G A C : Type) [Group G] [Group A] {P : Type} (W : P → Type)
    [∀ p, MulAction G (W p)] where
  X : G → C → A
  Y : ∀ p, W p → C → A
  act : G → A → A
  step : ∀ p g w c, Y p (g • w) c = X g c * act g (Y p w c)
  separate : Injective (fun c g => X g c)

namespace Labels
variable {C : Type} (z : Labels G A C W)

theorem recover (p : P) (g h : G) (w : W p) (hw : h • w = g • w) (c : C) :
    z.X g c = z.X h c * z.act h (z.Y p w c) * (z.act g (z.Y p w c))⁻¹ := by
  rw [← z.step, hw, z.step, mul_inv_cancel_right]

theorem from_values (p : P) (w : W p) {c d : C}
    (h : ∀ t, z.Y p t c = z.Y p t d) : c = d := by
  apply z.separate
  funext g
  exact mul_right_cancel (show z.X g c * z.act g (z.Y p w d) =
    z.X g d * z.act g (z.Y p w d) by rw [← h w, ← z.step, h w, ← z.step, h])

end Labels

variable [Finite G] {slots : P → ℕ} (D : PointData G W slots)

namespace PointData

theorem same {ρ : G →* MulAut A} (p : P) (c d : Z1 ρ)
    {t : Fin (slots p) → MulAction.stabilizer G (D.base p)}
    (ht : Subgroup.closure (Set.range t) = ⊤)
    (h : ∀ i, c.val (t i) = d.val (t i)) {g : G} (hg : g • D.base p = D.base p) :
    c.val g = d.val g := by
  let B := MulAction.stabilizer G (D.base p)
  have u : Subgroup.closure (Set.range t) ≤ (Z1.agree c d).comap B.subtype := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i,rfl⟩
    exact h i
  rw [ht] at u
  exact u (show (⟨g,hg⟩ : B) ∈ ⊤ from trivial)

variable [Fintype P] [Finite A] (ρ : G →* MulAut A)

include D in
theorem partition :
    ∃ (C : Type) (_ : Finite C) (_ : Nonempty C), Nonempty (Labels G A C W) ∧
      Nat.card (Z1 ρ) ≤ Nat.card A ^ (∑ p, slots p) * Nat.card C := by
  classical
  choose t ht using fun p => rank_le_iff_tuple.mp (D.small p)
  let record : Z1 ρ → (p : P) → Fin (slots p) → A := fun c p i => c.val (t p i)
  obtain ⟨a,ha⟩ := exists_large_fiber record
  let C := {c : Z1 ρ // record c = a}
  have nc : Nonempty C := by
    have : Nonempty (Z1 ρ) := ⟨⟨fun _ => 1,by intro x y; simp⟩⟩
    by_contra hc
    have : IsEmpty C := not_nonempty_iff.mp hc
    have hp : 0 < Nat.card (Z1 ρ) := Nat.card_pos
    change _ ≤ _ * Nat.card C at ha
    rw [Nat.card_eq_zero.mpr (Or.inl this), mul_zero] at ha
    exact hp.not_ge ha
  let b := Classical.choice nc
  let X : G → C → A := fun g c => c.val.val g * (b.val.val g)⁻¹
  let α : G → A → A := fun g x => b.val.val g * (ρ g) x * (b.val.val g)⁻¹
  have formula (g h : G) (c : C) : X (g*h) c = X g c * α g (X h c) := by
    unfold X α
    rw [c.val.property, b.val.property, map_mul, map_inv, mul_inv_rev]
    simp only [mul_assoc, inv_mul_cancel_left]
  have vanish (p : P) (c : C) (g : G) (hg : g • D.base p = D.base p) : X g c = 1 := by
    have he : record c.val = record b.val := c.property.trans b.property.symm
    exact mul_inv_eq_one.mpr (D.same p c.val b.val (ht p) (congrFun (congrFun he p)) hg)
  have well (p : P) (c : C) (g h : G) (he : g • D.base p = h • D.base p) :
      X g c = X h c := by
    have hd : (h⁻¹ * g) • D.base p = D.base p := by
      rw [mul_smul, he, inv_smul_smul]
    calc
      _ = X (h * (h⁻¹*g)) c := by rw [mul_inv_cancel_left]
      _ = _ := by rw [formula,vanish p c _ hd]; simp [α]
  choose rep hr using D.cover
  refine ⟨C, inferInstance, nc, ⟨⟨X, fun p w => X (rep p w), α, ?_, ?_⟩⟩, ?_⟩
  · intro p g w c
    rw [← formula]
    exact well p c _ _ (by rw [hr,mul_smul,hr])
  · intro c d h
    exact Subtype.ext (Subtype.ext (funext fun g => mul_right_cancel (congrFun h g)))
  · rw [Nat.card_pi] at ha
    simpa only [Nat.card_fun,Nat.card_fin,← Finset.prod_pow_eq_pow_sum] using ha

include D in
theorem counting {b : ℝ}
    (localEstimate : ∀ (C : Type) [Finite C] [Nonempty C], Labels G A C W →
      log (Nat.card C) ≤ b * log (Nat.card A)) :
    log (Nat.card (Z1 ρ)) ≤ (((∑ p, slots p) : ℕ) + b) * log (Nat.card A) := by
  obtain ⟨C,fin,ne,⟨z⟩,h⟩ := D.partition ρ
  have : Nonempty (Z1 ρ) := ⟨⟨fun _ => 1,by intro x y; simp⟩⟩
  have ha : (0:ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  have hc : (0:ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos
  have hl := Real.log_le_log (show (0:ℝ) < Nat.card (Z1 ρ) by exact_mod_cast Nat.card_pos)
    (Nat.cast_le.mpr h)
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) hc.ne',Real.log_pow] at hl
  linarith only [hl,localEstimate C z]

end PointData
#print axioms PointData.counting
#print axioms Labels.from_values
end Harbater
