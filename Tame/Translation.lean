module
public import Tame.Complement

@[expose] public section

/-! Translation by the negative of the complete reading. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Finset
namespace Tame
namespace Polar
noncomputable section
variable {V X P : Type*} [Fintype V] [Flags X] {m : Meter X}
  {w : V → ℝ} {phi : (V → X) → X}

def subtract (m : Meter X) (p : Reg P) (x : X) := cadd x (neg m p.bits)

theorem two_way (hw : Weights w) (H : Ops.PriceLaw w m phi)
    (p : Reg P) (x : V → X) (hx : ∀ i, m.Ch p.bits (x i)) :
    phi (fun i => subtract m p (x i)) = subtract m p (phi x) ∧
    cadd (phi (fun i => subtract m p (x i))) (m.read p) = phi x := by
  let u := m.read p
  let v := neg m p.bits
  let y := fun i => cadd (x i) v
  have hu : m.Ch p.bits u := m.ch_read p.balanced p.dep
  have hv : m.Ch p.bits v := neg_ch _ _
  have huv : cadd u v = 0 := read_neg m p
  have hxy (i : V) : pair (x i) v = -pair (x i) u := complement_pair m p (hx i)
  have h1 := exact_pair hw H x hu hv huv hxy
  have h2 := exact_pair hw H y hu hv huv (fun i => balanced_shift huv (hxy i))
  have h3 : pair (phi y) v = pair (phi x) v + size v^2 := by
    have he (i : V) : w i * pair (y i) u =
        w i * pair (x i) u - w i * size v^2 := by
      have hi : pair (y i) u = pair (x i) u - size v^2 := by
        have hk := balanced_shift huv (hxy i)
        rw [pair_cadd_right,hxy i] at hk
        change pair (cadd (x i) v) u = _
        linarith only [hk]
      rw [hi,mul_sub]
    rw [h2.2,h1.2,h2.1,h1.1]
    simp_rw [he]
    rw [sum_sub_distrib,← sum_mul,hw.total]
    ring
  have he : size u = size v := by
    have h := pair_cadd_left u v
    have k := pair_cadd_right u v
    rw [huv,pair_zero_left] at h k
    apply (sq_eq_sq₀ (size_nonneg u) (size_nonneg v)).mp
    linarith only [h,k]
  have hd : dist (phi y) (phi x) ≤ size v := le_trans (H.lip y x)
    (hw.uniform (fun i => (dist_cadd_left (x i) v).le))
  refine ⟨eq_translate hd h3, Eq.symm (eq_translate (z := u) ?_ ?_)⟩
  · rw [dist_comm,he]
    exact hd
  · change pair (phi x) u = pair (phi y) u + size u^2
    rw [he]
    linarith only [h1.2,h2.2,h3]

theorem translate (hw : Weights w) (H : Ops.PriceLaw w m phi)
    (p : Reg P) (x : V → X) (hx : ∀ i, m.Ch p.bits (x i))
    {F : X} (hF : m.Ch p.bits F) :
    pair (phi (fun i => subtract m p (x i))) F = pair (phi x) F - pair (m.read p) F := by
  obtain ⟨h1,h2⟩ := two_way hw H p x hx
  have h := pair_cadd (phi x) (neg m p.bits) F
  rw [pair_comm _ F,pair_comm _ F,complement_pair m p hF,pair_comm F (m.read p),
    pair_comm F,← show phi (fun i => subtract m p (x i)) = cadd (phi x) (neg m p.bits) from h1] at h
  have k := pair_cadd (phi (fun i => subtract m p (x i))) (m.read p) F
  rw [h2] at k
  linarith

end
end Polar
end Tame
