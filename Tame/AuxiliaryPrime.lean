module
public import Tame.RamifiedProduct

@[expose] public section

/-! A small odd prime at which the finite Galois extension is unramified. -/
open Real NumberField
open scoped NumberField

namespace Tame

theorem auxiliary_prime (F : Type*) [Field F] [NumberField F] [IsGalois ℚ F] :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧
      Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}) ∧
      log p ≤ log 3 + 2 * rootLog F := by
  let P := ramifiedProduct F
  have hP : 0 < P := ramifiedProduct_pos F
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := 2 * P + 1) (by omega)
  have hn : ¬p ∣ 2 * P := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hd)
  have hne : 2 ≠ p := fun h => hn (h ▸ dvd_mul_right _ _)
  refine ⟨p, hp, lt_of_le_of_ne hp.two_le hne, ?_, ?_⟩
  · apply (not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) (Nat.prime_iff_prime_int.mp hp)).mp
    intro h
    have hm := Nat.mem_primeFactors.mpr ⟨hp,Int.natCast_dvd.mp h,(absDiscr_pos F).ne'⟩
    have hd' : p ∣ P := Finset.dvd_prod_of_mem (fun x => x) hm
    exact hn (hd'.trans (dvd_mul_left _ _))
  · have he : p ≤ 3 * P := (Nat.le_of_dvd (by omega) hd).trans (by omega)
    have h := log_le_log (Nat.cast_pos.mpr hp.pos)
      (show (p : ℝ) ≤ 3 * P by exact_mod_cast he)
    rw [log_mul (by norm_num) (Nat.cast_ne_zero.mpr hP.ne')] at h
    exact h.trans (add_le_add_right (log_ramifiedProduct F) _)

end Tame
