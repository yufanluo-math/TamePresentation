module
public import Tame.GeometricReduction
public import OAI.NumberTheory.ShaFiniteness.Initial.Theory
public import OAI.NumberTheory.ShaFiniteness.Assembly.Guests

@[expose] public section

/-! Actual parameter specialization. A single spectator and opening
constant work for every finite table. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits NumberField
open scoped NumberField
namespace Tame.Table
noncomputable section
variable (t : Table) (sp : Spectator)

def script : Script where
  K := t.L
  S := sp.S
  n := sp.n

theorem eligible : Unram (t.script sp).K t.p :=
  (NumberField.not_dvd_discr_iff_isUnramifiedIn t.L (𝓞 t.L)
    (Nat.prime_iff_prime_int.mp t.p.property)).mpr t.unramified

theorem invites : ∃ sp : Spectator, ∀ t : Table, Init.Invites (t.script sp) := by
  obtain ⟨sp,h₁,h₂⟩ := Assembly.spectator
  exact ⟨sp,fun t => ⟨t.sqrtI,h₁,h₂⟩⟩

theorem initial [TapeTheory] [InitialTheory] :
    ∃ (C : ℝ) (sp : Spectator), 1 ≤ C ∧ ∀ t : Table,
      ∃ M : Model (t.script sp), M.menu = ⊤ ∧ Opening C (t.script sp) M.fee := by
  obtain ⟨sp,hi⟩ := invites
  obtain ⟨C,hC,h⟩ := InitialTheory.start
  exact ⟨C,sp,hC,fun t => h _ (hi t) sp.room⟩

theorem canonical_flags : FlagTheory.{1} := inferInstance

end
end Tame.Table
