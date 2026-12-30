module
public import Tame.GaloisCompactness
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.RamificationInertia.Galois

@[expose] public section

/-!
The field and group in Theorem A. We impose no archimedean splitting
condition. All quantifiers below range over number fields and actual prime
ideals of their integer rings.
-/
open NumberField IsDedekindDomain
open scoped NumberField

namespace Tame

variable (K : Type*) [Field K] [NumberField K]

abbrev PrimePlace := HeightOneSpectrum (𝓞 K)

variable (S : Finset (PrimePlace K))

/-- Over finite places residue extensions are separable. The second condition
is exactly that the residue characteristic does not divide the ramification index. -/
def Admissible (E : Type*) [Field E] [NumberField E] [Algebra K E] : Prop :=
  ∀ v : PrimePlace K, ∀ w : PrimePlace E, w.asIdeal.LiesOver v.asIdeal →
    (v ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1) ∧
    ((w.asIdeal.ramificationIdx (𝓞 K) : ℕ) : (𝓞 K) ⧸ v.asIdeal) ≠ 0

abbrev FiniteLayer := FiniteGaloisIntermediateField K (AlgebraicClosure K)

def GoodLayer (L : FiniteLayer K) : Prop :=
  letI : NumberField L := NumberField.of_module_finite K L
  Admissible K S L

abbrev TameLayer := {L : FiniteLayer K // GoodLayer K S L}

/-- The compositum in a fixed algebraic closure. -/
noncomputable def tameField : IntermediateField K (AlgebraicClosure K) :=
  ⨆ L : TameLayer K S, L.val.toIntermediateField

instance tameField_galois : IsGalois K (tameField K S) := by
  unfold tameField
  have hN : ∀ L : TameLayer K S, Normal K L.val.toIntermediateField :=
    fun L => L.val.isGalois.to_normal
  have := IntermediateField.normal_iSup K (AlgebraicClosure K)
    (fun L : TameLayer K S => L.val.toIntermediateField)
  exact ⟨⟩

theorem layer_le (L : TameLayer K S) :
    L.val.toIntermediateField ≤ tameField K S :=
  le_iSup (fun L : TameLayer K S => L.val.toIntermediateField) L

theorem tameField_le_iff (F : IntermediateField K (AlgebraicClosure K)) :
    tameField K S ≤ F ↔ ∀ L : TameLayer K S, L.val.toIntermediateField ≤ F :=
  iSup_le_iff

theorem tameField_mono {S S' : Finset (PrimePlace K)} (h : S ⊆ S') :
    tameField K S ≤ tameField K S' := by
  apply (tameField_le_iff K S _).mpr
  rintro ⟨L,hL⟩
  have hl : GoodLayer K S' L := by
    intro v w hw
    obtain ⟨he, ht⟩ := hL v w hw
    exact ⟨fun hn => he (fun hv => hn (h hv)), ht⟩
  exact layer_le K S' ⟨L,hl⟩

/-- The full group of the maximal tame extension with the prescribed support,
equipped via typeclass inference with the Krull topology. -/
abbrev Gtame := Gal(tameField K S/K)

theorem tame_iff_rank_bound :
    TopologicallyFG (Gtame K S) ↔
    ∃ d : ℕ, ∀ L : FiniteGaloisIntermediateField K (tameField K S),
      Group.rank Gal(L/K) ≤ d :=
  galois_fg_iff

end Tame
