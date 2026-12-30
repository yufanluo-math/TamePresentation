module
public import Tame.Decomposition
public import OAI.NumberTheory.RankCircuits.Place.Weak

@[expose] public section

/-! Realizing p-adic rows in the embedding convention used by OpenAI. -/

open NumberField MulAction OAI.NumberTheory.RankCircuits
open scoped NumberField Pointwise

namespace Tame
variable {L : Type*} [Field L] [NumberField L] {p : Nat.Primes}

def placePrime (ι : FinEmb L p) : Ideal (𝓞 L) where
  carrier := {x | ‖ι (x : L)‖ < 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ‖ι ((x : L) + (y : L))‖ < 1
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  smul_mem' a x hx := by
    change ‖ι ((a : L) * (x : L))‖ < 1
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (finEmb_norm_le_one ι a)).trans_lt hx

theorem mem_placePrime (ι : FinEmb L p) (x : 𝓞 L) :
    x ∈ placePrime ι ↔ ‖ι (x : L)‖ < 1 := Iff.rfl

theorem placePrime_prime (ι : FinEmb L p) : (placePrime ι).IsPrime := by
  constructor
  · intro h
    have hm : (1 : 𝓞 L) ∈ placePrime ι := by rw [h]; trivial
    simp [mem_placePrime] at hm
  · intro x y h
    change ‖ι ((x : L) * (y : L))‖ < 1 at h
    rw [map_mul, norm_mul] at h
    rw [mem_placePrime, mem_placePrime]
    by_contra! hn
    exact h.not_ge (one_le_mul_of_one_le_of_one_le hn.1 hn.2)

theorem placePrime_contains (ι : FinEmb L p) :
    (p.val : 𝓞 L) ∈ placePrime ι := by
  change ‖ι (algebraMap (𝓞 L) L (p.val : 𝓞 L))‖ < 1
  rw [map_natCast, map_natCast]
  exact cp_norm_nat_lt.mpr dvd_rfl

instance placePrime_maximal (ι : FinEmb L p) : (placePrime ι).IsMaximal := by
  apply (placePrime_prime ι).isMaximal
  intro h
  have hm := placePrime_contains ι
  rw [h, Ideal.mem_bot] at hm
  exact Nat.cast_ne_zero.mpr p.property.ne_zero hm

instance placePrime_liesOver (ι : FinEmb L p) :
    (placePrime ι).LiesOver (Ideal.span {(p.val : ℤ)}) := by
  apply (Ideal.liesOver_span_iff (placePrime_prime ι).ne_top
    (Nat.prime_iff_prime_int.mp p.property)).mpr
  rw [map_natCast]
  exact placePrime_contains ι

variable [IsGalois ℚ L]

theorem cyclic_placePrime (ι : FinEmb L p)
    (hu : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(p.val : ℤ)})) :
    IsCyclic (stabilizer Gal(L/ℚ) (placePrime ι)) :=
  cyclic_decomposition p.property hu _

omit [IsGalois ℚ L] in
theorem place_coset (ι : FinEmb L p) (u v : Gal(L/ℚ))
    (h : ∀ x : L, ‖ι (u x)‖ = ‖ι (v x)‖) :
    u * v⁻¹ ∈ stabilizer Gal(L/ℚ) (placePrime ι) := by
  rw [mem_stabilizer_iff]
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, mul_inv_rev, inv_inv,
    mem_placePrime, mem_placePrime]
  change ‖ι (v (u.symm (x : L)))‖ < 1 ↔ ‖ι (x : L)‖ < 1
  rw [← h, AlgEquiv.apply_symm_apply]

end Tame
