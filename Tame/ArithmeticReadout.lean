module
public import Tame.FiniteReadout
public import Tame.CheapFamily

@[expose] public section

/-! From a single auxiliary flag for each sufficiently large prime
to the simultaneous potential on the actual family. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real Filter

namespace Tame
open Comparison
noncomputable section
variable [TapeTheory] {D : Script} (S : FS D) {d : ℝ}

abbrev digit (d : ℝ) (q : Nat.Primes) := pushF (S.readout q d)

theorem digit_readout (hd : 0 < d) {A : Set S.State}
    (h : ∀ x ∈ A, Lives S.cheapLattice x) :
    Readout (digit S d) cofinite d A where
  positive := hd
  zero q := (S.grade_readout q hd.le).toPush.push_zero
  asymptotic := S.dist_push_readout_tendsto hd.le
  exact_dist q _ hx _ hy := S.dist_push_readout_cheap q hd.le (h _ hx) (h _ hy)
  add q _ hx _ hy := S.push_readout_cadd q hd.le (h _ hx) (h _ hy)

namespace Table
open Packet
variable [OpsTheory] {t : Table} {sp : Spectator}
  {M : Model (t.script sp)} (T : TensorModel (t.site sp M))
  {ξ : ℝ} {s : Packet t ξ} {N l : ℕ} {p : Reg (s.P N l)} {y : Reg (Positions l)}
  (hpy : Disjoint p.bits y.bits) (i j : t.I) (f : Mask t.H) (α h : ℝ)

def RootBounds (d ε : ℝ) (q : Nat.Primes) : Prop :=
  let z := family T t.g hpy i j f α h
  let R := Tame.digit M.toFS d q
  ∃ Z, dist Z (R (center T t.g hpy α)) ≤ √d/2 ∧
    d * (1/200) ≤ pair Z (R z.S) ∧
    ∀ a < N, |pair Z (R (z.D a)) - pair Z (R (z.T (a+1)))| ≤ d * ε

theorem potential {ε : ℝ} (hd : 0 < d)
    (hr : ∀ᶠ q in cofinite, RootBounds T hpy i j f α h d ε q) :
    let z := family T t.g hpy i j f α h
    Simultaneous cadd z.B z.T z.D z.S N ε := by
  have H := digit_readout M.toFS hd (family_lives M T hpy i j f α h)
  exact Readout.simultaneous (z := family T t.g hpy i j f α h)
    (center T t.g hpy α) H hr

def EventualRoot (α : ℝ) : Prop :=
  ∃ ξ : ℝ, 0 < ξ ∧ ∃ s : Packet t ξ,
    ∀ᶠ l : ℕ in atTop, ∀ {p : Reg (s.P steps l)} {y : Reg (Positions l)}
      (hp : Disjoint p.bits y.bits) (i j : t.I), i ≠ j → ∀ f, t.Binary i j f →
      ∀ h : ℝ, 0 < h → ∃ d > 0, ∀ᶠ q in cofinite, RootBounds T hp i j f α h d (1/1000) q

theorem upper_of_root (hr : EventualRoot T α) : UpperFor T α := by
  obtain ⟨ξ,hξ,s,hs⟩ := hr
  refine ⟨ξ,hξ,s,?_⟩
  filter_upwards [hs] with l hl
  intro p y hp i j hij f hf h hh
  obtain ⟨d,hd,hq⟩ := hl hp i j hij f hf h hh
  exact potential T hp i j f α h hd hq

end Table
end
end Tame
