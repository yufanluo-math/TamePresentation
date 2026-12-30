module
public import Tame.FamilyLower
public import Tame.ActualPlaces
public import Tame.FromComparisons
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical

@[expose] public section

/-! Assembly using the actual test family. Two mathematical targets remain
in this reduction: exact coincidence, and the simultaneous upper comparison.
The finite-group quotient input is exposed separately. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real Filter

namespace Tame
open Comparison
noncomputable section

namespace Table
open Packet

variable (t : Table)
abbrev weight : t.V → ℝ := VPlace.weight

def Binary (i j : t.I) (f : Mask t.H) : Prop :=
  f 1 = 1 ∧ ∀ b : Bit, Nat.card t.J ≤ 3 * {u | t.bit i j f u = b}.ncard

variable {t} {F : Type} {u : Ops.Site t.weight F}

def UpperFor (T : TensorModel u) (α : ℝ) : Prop :=
  ∃ ξ : ℝ, 0 < ξ ∧ ∃ s : Packet t ξ,
    ∀ᶠ l : ℕ in atTop, ∀ {p : Reg (s.P steps l)} {y : Reg (Positions l)}
      (hp : Disjoint p.bits y.bits) (i j : t.I), i ≠ j → ∀ f, t.Binary i j f →
      ∀ h : ℝ, 0 < h →
        let z := family T t.g hp i j f α h
        Simultaneous cadd z.B z.T z.D z.S steps (1/1000)

theorem tests_of_upper {T : TensorModel u} {α : ℝ} (hα : 0 < α)
    (hc : Coincidence T) (hu : UpperFor T α) :
    ∃ r : ℝ, r ≤ 1/1000 ∧ ∀ δ : ℝ, 0 < δ → ∃ z : Family u.X,
      -α * t.θ - r ≤ z.slope + δ ∧ z.Good cadd := by
  obtain ⟨ξ,_,s,hs⟩ := hu
  obtain ⟨l,hl,hp,hb⟩ := ((eventually_gt_atTop 0).and
    ((penalty_small s α).and hs)).exists
  obtain ⟨p,y,hd,_⟩ := s.separate_registers steps l ∅
  obtain ⟨i,j,hij,hg⟩ := common_pair T t.g p hc t.g_width
  obtain ⟨f,hf⟩ := t.mask_exists hij
  refine ⟨_,hp,fun δ hδ => ?_⟩
  obtain ⟨h,hh,hδ'⟩ := large_prefix hα hδ
  have : NeZero steps := ⟨by decide⟩
  refine ⟨family T t.g hd i j f α h,?_,?_,?_,?_⟩
  · exact lower T t.g hd i j f t.weights hl hα (hg f) hh hδ'
  · exact signs T t.g hd i j f α h
  · exact (test_length (u := u) (p := p) i j f h hl).le
  · exact hb hd i j hij f hf h hh

end Table

def GeometricInput (c : ℝ) : Prop :=
  0 < c ∧ ∀ t : Table, ∃ (F : Type) (u : Ops.Site t.weight F) (T : TensorModel u),
    Coincidence T ∧ Table.UpperFor T (c * t.height)

theorem comparisons_of_geometry {c : ℝ} (hg : GeometricInput c) : TwoComparisons.{1} c := by
  intro t
  obtain ⟨_,u,T,hc,hu⟩ := hg.2 t
  have ha := mul_pos hg.1 (zero_lt_one.trans_le t.height_ge_one)
  exact ⟨u.X,inferInstance,cadd,t.tests_of_upper ha hc hu⟩

universe v
theorem tame_of_geometry {c : ℝ} (ps : PaganoShusterman.{0,0}) (hg : GeometricInput c)
    (K : Type v) [Field K] [NumberField K] (S : Finset (PrimePlace K)) :
    TopologicallyFG (Gtame K S) :=
  tame_of_comparisons ps (comparisons_of_geometry hg) K S

end
end Tame
