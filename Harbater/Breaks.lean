module
public import Harbater.Relative
public import Harbater.LocalCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DisplacementBasic

@[expose] public noncomputable section
namespace Harbater
open Tame Real NumberField
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.P2
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Window Filter Guard
variable {F E : Level} {m n : ℕ} {S : Support}

/-- A fixed threshold for the positive upper breaks of the ground field. -/
def Threshold (F : Level) (m : ℕ) : Prop :=
  ∀ v : FPlace F, v.inertiaOver ℚ ≠ ⊥ →
    (1+v.breakBound ℚ)*period v ≤ m

lemma threshold_exists (F : Level) : ∃ m, Threshold F m := by
  have hf := eventually_cofinite.mp (eventually_inertiaOver_eq_bot F)
  obtain ⟨B,hB⟩ := (hf.image fun w => (1+w.breakBound ℚ)*period w).bddAbove
  obtain ⟨m,hm⟩ := exists_nat_gt B
  exact ⟨m,fun w hw => le_trans (hB (Set.mem_image_of_mem _ hw)) hm.le⟩

lemma Threshold.clean (hm : Threshold F m) (w : FPlace F) (hp : (m:ℝ) < log w.p.val) :
    w.inertiaOver ℚ = ⊥ := by
  by_contra h
  exact hp.not_ge ((le_mul_of_one_le_left (period_pos w).le
    (le_add_of_nonneg_right (w.breakBound_nonneg ℚ))).trans (hm w h))

lemma covers {p : Nat.Primes} (hp : p.val ∣ supportProduct S) : rational p ∈ S := by
  rw [supportProduct,p.prop.prime.dvd_finsetProd_iff] at hp
  obtain ⟨a,ha,h⟩ := hp
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
  have e := (Nat.prime_dvd_prime_iff_eq p.prop (residualPrime_prime v)).mp h
  rw [show rational p = v from residual_inj ((rational_prime p).trans e)]
  exact hv

variable [Algebra F E] [IsGalois F E]

lemma Threshold.funded (hm : Threshold F m) (hn : m ≤ n) (ht : TameOver F E (supportProduct S)) :
    Funded E S n := by
  have le : (m:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · intro w
    by_cases he : (w.below F).inertiaOver ℚ = ⊥
    · refine ⟨0,le_rfl,.inl rfl,fun u hu => upper_vanish ht w u hu ?_⟩
      exact bot_unique (((w.below F).upper_le ℚ u).trans he.le)
    have h := (hm _ he).trans le
    rw [Guard.period,FPlace.p_below] at h
    refine ⟨_,(w.below F).breakBound_nonneg ℚ,.inr h,fun u hu => ?_⟩
    exact upper_vanish ht w u (lt_of_le_of_lt ((w.below F).breakBound_nonneg ℚ) hu)
      ((w.below F).upper_eq_bot ℚ hu)
  intro w hw
  rw [marks,Finset.mem_union,mem_smallSet,mem_ratSet,not_or] at hw
  have e : (w.below F).inertiaOver ℚ = ⊥ :=
    hm.clean _ (by rw [FPlace.p_below]; exact le.trans_lt (not_le.mp hw.1))
  exact ⟨unramified_base ht w e (mt covers hw.2),not_le.mp hw.1⟩

#print axioms threshold_exists
#print axioms Threshold.funded

end Harbater
