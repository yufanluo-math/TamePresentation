module
public import Statement.Proof

/-!
The statements in the notation of Section 1. In particular, the lower bound
in Theorem A is attained along a sequence *in* the specified family of
finite sets. No assertions about ramification at infinity are imposed.
-/
@[expose] public noncomputable section
open scoped Classical NumberField
open NumberField NumberField.InfinitePlace IsDedekindDomain Real Filter
namespace Paper
open Statement
set_option maxHeartbeats 2500000

variable (K : Type*) [Field K] [NumberField K]

/-- A finite set S of primes of K containing every archimedean prime. -/
abbrev Support := {S : Finset (Statement.Prime K) // ∀ v : InfinitePlace K, Sum.inr v ∈ S}

/-- S∞ itself, with no finite primes. -/
def infinity : Support K :=
  ⟨(∅ : Finset (HeightOneSpectrum (𝓞 K))).disjSum Finset.univ, fun _ => by simp⟩

/-- A support with the prescribed finite primes. -/
def full (S : Finset (Statement.Prime K)) : Support K :=
  ⟨S.toLeft.disjSum Finset.univ, fun _ => by simp⟩

lemma full_eq (S : Finset (Statement.Prime K)) :
    field K (full K S).val = field K S ∧ x K (full K S).val = x K S := by
  constructor
  · rw [agree, agree]
    exact Harbater.Article.archimedean K S Finset.univ
  · simp only [x, rationalPrimes, full, Finset.toLeft_disjSum]

/-- Theorem A, with S ⊇ S∞ throughout. -/
theorem theorem_A :
    ∃ d : Support K → ℕ,
      (∀ S, allowed K S.val (field K S.val) ∧ minimum K (field K S.val) (d S)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ S : Support K,
        (d S : ℝ) ≤ C * (1 + x K S.val / log (2 + x K S.val))) ∧
      (∃ S : ℕ → Support K,
        Tendsto (fun n => x K (S n).val) atTop atTop ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          (1-ε)*x K (S n).val / log (x K (S n).val) ≤ d (S n)) := by
  obtain ⟨d, hd, ⟨C,hC,hu⟩, s, hs, hl⟩ := Statement.theorem_A K
  have same (T : Finset (Statement.Prime K)) : d (full K T).val = d T := by
    have a := (hd (full K T).val).2
    rw [(full_eq K T).1] at a
    exact IsLeast.unique a (hd T).2
  have mass (T : Finset (Statement.Prime K)) := (full_eq K T).2
  refine ⟨fun S => d S.val, fun S => hd S.val, ⟨C,hC,fun S => hu S.val⟩,
          fun n => full K (s n), ?_, ?_⟩
  · simpa only [mass] using hs
  · simpa only [mass,same] using hl

/-- The support S(N) over the rationals includes the prime at infinity. -/
def supportQ (N : ℕ) : Support ℚ :=
  ⟨Harbater.Article.support N, Harbater.Article.support_infinite N⟩

theorem supportQ_finite {N : ℕ} (hN : 1 ≤ N) (v : HeightOneSpectrum (𝓞 ℚ)) :
    Sum.inl v ∈ (supportQ N).val ↔ ringChar ((𝓞 ℚ) ⧸ v.asIdeal) ∣ N :=
  Harbater.Article.support_finite hN v

/-- Corollary 1.2 on the concrete support S(N), including N = 1. -/
theorem corollary :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → Squarefree N →
    ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H],
    ∀ f : Gal(field ℚ (supportQ N).val/ℚ) →* H,
      @Continuous _ _ (krullTopology ℚ (field ℚ (supportQ N).val)) _ f →
      Function.Surjective f → (Group.rank H : ℝ) ≤ log N + C := by
  obtain ⟨C,h⟩ := Statement.corollary
  exact ⟨C, fun N hN hs => h N hN hs _ (supportQ_finite hN) (supportQ N).property⟩

variable (k : Type) [Field k] [NumberField k]

/-- Theorem B on precisely the supports of Section 1. -/
theorem theorem_B (S : Support k) :
    allowed k S.val (field k S.val) ∧
    ∃ d r : ℕ, minimum k (field k S.val) d ∧
      IsLeast {m | relations k (field k S.val) d m} r ∧
      0 ≤ (r : ℤ) - d ∧
      (r : ℤ) - d ≤
        if 0 < nrRealPlaces k ∨ 2 ≤ (rationalPrimes k S.val).card then
          (nrRealPlaces k : ℤ) + nrComplexPlaces k - 1
        else (nrRealPlaces k : ℤ) + nrComplexPlaces k :=
  Statement.theorem_B k S.val

/-- A balanced presentation on a minimal generating set over the rationals. -/
theorem balanced (S : Support ℚ) :
    ∃ d : ℕ, minimum ℚ (field ℚ S.val) d ∧
      IsLeast {m | relations ℚ (field ℚ S.val) d m} d := by
  obtain ⟨_,d,r,hd,hr,lo,hi⟩ := theorem_B ℚ S
  have e := card_add_two_mul_card_eq_rank ℚ
  rw [Module.finrank_self] at e
  rw [ite_eq_left (Or.inl (by omega : 0 < nrRealPlaces ℚ))] at hi
  have eq : r = d := by omega
  exact ⟨d, hd, eq ▸ hr⟩

/-- Finite presentation when every finite prime is unramified. -/
theorem unramified :
    (infinity k).val.toLeft = ∅ ∧
    allowed k (infinity k).val (field k (infinity k).val) ∧
    ∃ d r : ℕ, minimum k (field k (infinity k).val) d ∧
      IsLeast {m | relations k (field k (infinity k).val) d m} r := by
  obtain ⟨h,d,r,hd,hr,_⟩ := theorem_B k (infinity k)
  exact ⟨by simp only [infinity, Finset.toLeft_disjSum], h, d, r, hd, hr⟩

end Paper
