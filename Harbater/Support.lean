module
public import Harbater.PlaceData
public import Harbater.Price
public import Harbater.Conclusion

/-! Uniform prime estimates on the actual set of marked places. -/
@[expose] public section
noncomputable section
namespace Harbater
open Tame Real NumberField
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false

def rationalSet (S : Support) : Finset Nat.Primes :=
  S.image fun v => ⟨residualPrime v, residualPrime_prime v⟩

@[simp] lemma mem_ratSet {S : Support} {p : Nat.Primes} :
    p ∈ rationalSet S ↔ rational p ∈ S := by
  rw [rationalSet,Finset.mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rwa [show rational ⟨residualPrime v,residualPrime_prime v⟩ = v from
      residual_inj (rational_prime _)]
  · intro hp
    exact ⟨_,hp,Subtype.ext (rational_prime _)⟩

lemma sum_ratSet (S : Support) :
    ∑ p ∈ rationalSet S, log p.val = size S := by
  have h : (rationalSet S).image Subtype.val = rationalSupport S := by
    rw [rationalSet,Finset.image_image]
    rfl
  rw [size,log_supportProduct,← h,Finset.sum_image (fun _ _ _ _ => Subtype.ext)]
  exact Finset.sum_congr rfl (fun _ _ => rfl)

lemma size_insert (S : Support) :
    size (insert (rational third) S) ≤ size S + log 3 := by
  rw [size, log_supportProduct, size, log_supportProduct, rationalSupport, Finset.image_insert,
    rational_prime,show third.val = 3 from rfl, rationalSupport]
  by_cases h : 3 ∈ S.image residualPrime
  · rw [Finset.insert_eq_of_mem h]
    exact le_add_of_nonneg_right (log_nonneg (by norm_num))
  · rw [Finset.sum_insert h, Nat.cast_ofNat, add_comm]

def smallSet (n : ℝ) : Finset Nat.Primes :=
  ((Set.finite_Iic ⌊exp n⌋₊).preimage (f := (Subtype.val : Nat.Primes → ℕ))
    Subtype.val_injective.injOn).toFinset

@[simp] lemma mem_smallSet (n : ℝ) (p : Nat.Primes) :
    p ∈ smallSet n ↔ log p.val ≤ n := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
  simp only [smallSet, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_Iic,
    Nat.le_floor_iff (exp_pos n).le, log_le_iff_le_exp hp]

lemma small_card (n : ℝ) : ((smallSet n).card : ℝ) ≤ exp n + 1 := by
  have h : (smallSet n).image Subtype.val ⊆ Finset.range (⌊exp n⌋₊+1) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (exp_pos n).le,
      ← log_le_iff_le_exp (by exact_mod_cast p.property.pos : (0:ℝ) < p.val)]
    exact (mem_smallSet ..).mp hp
  have k := Finset.card_le_card h
  rw [Finset.card_range, Finset.card_image_of_injective _ Subtype.val_injective] at k
  have e : ((smallSet n).card : ℝ) ≤ (⌊exp n⌋₊ : ℝ) + 1 := by exact_mod_cast k
  exact e.trans (add_le_add_left (Nat.floor_le (exp_pos _).le) _)

def marks (n : ℝ) (S : Support) := smallSet n ∪ rationalSet S

def charge (n : ℝ) (p : Nat.Primes) : ℝ :=
  if log p.val ≤ n then 16 else 8 * log p.val / n

lemma charge_pos {n : ℝ} (hn : 0 < n) (p : Nat.Primes) : 0 < charge n p := by
  have : 0 < log p.val := log_pos (by exact_mod_cast p.property.one_lt)
  unfold charge
  split <;> positivity

lemma sum_charges (S : Support) {n : ℝ} (hn : 0 < n) :
    ∑ p ∈ marks n S, (2 + 24 * charge n p) ≤
       (194/n) * size S + 386 * (exp n + 1) := by
  let T := smallSet n
  let Q := rationalSet S \ T
  have ht : ∑ p ∈ T, (2 + 24 * charge n p) ≤ 386 * (exp n + 1) := by
    calc
      _ = ∑ _p ∈ T, (386:ℝ) := Finset.sum_congr rfl fun p hp => by
        rw [charge,ite_eq_left ((mem_smallSet ..).mp hp)]; norm_num
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (small_card n) (by norm_num)
  have hq : ∑ p ∈ Q, (2 + 24 * charge n p) ≤ 194/n * size S := by
    calc
      _ ≤ ∑ p ∈ Q, 194/n * log p.val := by
        apply Finset.sum_le_sum
        intro p hp
        have h := mt (mem_smallSet n p).mpr (Finset.mem_sdiff.mp hp).2
        rw [charge,ite_eq_right h]
        exact largePrime _ _ hn (not_le.mp h).le
      _ ≤ _ := by
        rw [← Finset.mul_sum,← sum_ratSet]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          Finset.sdiff_subset (fun p _ _ => log_natCast_nonneg _)) (by positivity)
  have hu : marks n S = Q ∪ T := by
    ext p; simp only [marks,Q,T,Finset.mem_union,Finset.mem_sdiff]; tauto
  rw [hu, Finset.sum_union (show Disjoint Q T from Finset.sdiff_disjoint)]
  exact add_le_add hq ht

lemma unmarked (S : Support) {E : Level} (h : Admissible ℚ S E) (n : ℝ)
    (w : FPlace E) (hw : w.p ∉ marks n S) :
    w.inertiaOver ℚ = ⊥ ∧ n < log w.p.val := by
  rw [marks,Finset.mem_union,mem_smallSet,mem_ratSet,not_or] at hw
  refine ⟨Subgroup.card_eq_one.mp ?_,not_le.mp hw.1⟩
  have he : w.asIdeal.LiesOver (rational w.p).asIdeal := by
    exact (w.below_eq_iff (ratPlace w.p)).mp w.below_rat
  rw [FPlace.inertiaOver,show w.asIdeal = w.toPrime.asIdeal from rfl,inertia_card (rational w.p) w.toPrime]
  exact (h _ _ he).1 hw.2

#print axioms unmarked
#print axioms sum_charges
end Harbater
