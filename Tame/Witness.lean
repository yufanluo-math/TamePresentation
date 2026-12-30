module
public import Tame.FiniteReadout
public import OAI.NumberTheory.ShaFiniteness.Terminal.Short
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical

@[expose] public section

/-! A simultaneous witness at each vertex. Costs are bounded separately
for each switch and each binary value. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Terminal
open OAI.NumberTheory.HeckeWeil.AR
open scoped unitInterval

namespace Tame
namespace Aux
noncomputable section

variable {L : Type 1} [RankLat L] {D : Set L} {N : ℕ}

def Witness (p : Fin N → Bool → Link D) (S A : F L) (r v e : ℝ) : Prop :=
  ∃ (x : F L) (y : Fin N → F L), SimpleOn D x ∧ (∀ i, SimpleOn D (y i)) ∧
    dist x A ≤ r ∧ v ≤ pair x S ∧ ∀ i b, (p i b).cost x (y i) ≤ e

variable {p : Fin N → Bool → Link D} {S A B : F L} {r r' v v' e : ℝ}

theorem Witness.adjust (h : Witness p S A r v e)
    (hr : r + dist A B ≤ r') (hv : v' ≤ v) : Witness p S B r' v' e := by
  obtain ⟨x,y,hx,hy,ha,hb,hc⟩ := h
  exact ⟨x,y,hx,hy,(dist_triangle ..).trans ((add_le_add ha le_rfl).trans hr),hv.trans hb,hc⟩

theorem Witness.mix (hD : IsSublattice D) (h : Witness p S A r v e)
    (h' : Witness p S B r v' e) (t : I) :
    Witness p S (chord A B t) r ((1-(t:ℝ))*v + t*v') e := by
  obtain ⟨x,y,hx,hy,ha,hb,hc⟩ := h
  obtain ⟨x',y',hx',hy',ha',hb',hc'⟩ := h'
  have hl := sub_nonneg.mpr t.prop.2
  have hr := t.prop.1
  refine ⟨_,_,hx.chord hx' hD t,fun i => (hy i).chord (hy' i) hD t,?_,?_,?_⟩
  · apply (dist_chord_le ..).trans
    exact (add_le_add (mul_le_mul_of_nonneg_left ha hl)
      (mul_le_mul_of_nonneg_left ha' hr)).trans_eq (by ring)
  · exact (add_le_add (mul_le_mul_of_nonneg_left hb hl) (mul_le_mul_of_nonneg_left hb' hr)).trans
      (pair_chord ..)
  · intro i b
    apply ((p i b).cost_chord hx (hy i) hx' (hy' i) t).trans
    exact (add_le_add (mul_le_mul_of_nonneg_left (hc i b) hl)
      (mul_le_mul_of_nonneg_left (hc' i b) hr)).trans_eq (by ring)

theorem Witness.blend {ι : Type*} (hD : IsSublattice D) (f : ι → F L) (a : ι → ℝ)
    (h : ∀ i, Witness p S (f i) r (a i) e) (b : Blend ι) :
    Witness p S (b.eval f) r (b.avg a) e := by
  induction b with
  | leaf i => exact h i
  | fork _ _ t l r => exact l.mix hD r t

end
end Aux
end Tame
