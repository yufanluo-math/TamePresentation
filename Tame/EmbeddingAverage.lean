module
public import Tame.TransportPrice

@[expose] public section

/-! Uniform averages over all embeddings of the fixed number field. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits
namespace Tame.Aux
noncomputable section
variable (D : Script) {p : Nat.Primes} {f g : FinEmb D.K p → ℝ}

def av (f : FinEmb D.K p → ℝ) := ∑ w, D.g⁻¹ * f w

theorem av_const (p : Nat.Primes) (z : ℝ) : av D (p := p) (fun _ => z) = z := by
  have h : ∑ _ : FinEmb D.K p, D.g⁻¹ = 1 := D.sum_wt p
  rw [av,← Finset.sum_mul,h,one_mul]

theorem av_add (f g : FinEmb D.K p → ℝ) :
    av D (fun w => f w + g w) = av D f + av D g := by
  simp only [av,mul_add,Finset.sum_add_distrib]

theorem av_sub (f g : FinEmb D.K p → ℝ) :
    av D (fun w => f w - g w) = av D f - av D g := by
  simp only [av,mul_sub,Finset.sum_sub_distrib]

theorem av_mono (h : ∀ w, f w ≤ g w) : av D f ≤ av D g :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (inv_nonneg.mpr D.g_pos.le)

theorem av_le {z : ℝ} (h : ∀ w, f w ≤ z) : av D f ≤ z :=
  (av_mono D h).trans_eq (av_const D p z)

theorem le_av {z : ℝ} (h : ∀ w, z ≤ f w) : z ≤ av D f :=
  (av_const D p z).symm.trans_le (av_mono D h)

theorem sum_le_of_av_le {z : ℝ} (h : av D f ≤ z) : ∑ w, f w ≤ D.g * z := by
  rwa [av,← Finset.mul_sum,inv_mul_le_iff₀ D.g_pos] at h

end
end Tame.Aux
