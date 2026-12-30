module
public import Tame.Translation
public import Tame.PrefixGain

@[expose] public section

/-! Apply translation exactly once, then charge replacement at the endpoints. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame
namespace Polar
noncomputable section
variable {X : Type*} [Flags X]

theorem increment_change (A B D S : X) (h : ℝ) :
    increment B D S h - dist A B * size S ≤ increment A D S h := by
  have e := cross_le B A (cadd (dil h D) S) (dil h D)
  rw [cross_eq,dist_cadd_left,dist_comm B A] at e
  unfold increment
  linarith only [e]

theorem increment_shift {A B U V : X} (hab : A = cadd B V) (hba : cadd A U = B)
    (D S : X) (hd : pair D V = -pair D U) (hs : pair S V = -pair S U) (h : ℝ) :
    increment B D S h - pair U S ≤ increment A D S h := by
  have h1 := pair_cadd B V (cadd (dil h D) S)
  have h2 := pair_cadd A U (dil h D)
  have h3 := pair_super V (dil h D) S
  rw [← hab] at h1
  rw [hba] at h2
  rw [pair_comm V S,hs,pair_comm S U] at h3
  have hg : pair U (dil h D) + pair V (dil h D) = 0 := by
    rw [pair_comm U,pair_comm V]
    rcases le_total 0 h with hh|hh
    · rw [pair_dil_left hh,pair_dil_left hh,hd]
      ring
    · simp [dil_nonpos hh]
  unfold increment
  linarith only [h1,h2,h3,hg]

variable {P D S Z : Type*} {V F : Type} [Fintype V] {w : V → ℝ}
  [FlagTheory.{1}] {u : Ops.Site w F} (T : TensorModel u)

theorem shifted_prefix (hw : Weights w) (p : Reg P) (x : V → P → Z)
    (hx : ∀ i, Balanced (fun j => x i (p j))) (d : P → D) (s : P → S)
    (hds : Balanced (fun i => (d (p i),s (p i)))) {t h : ℝ} (hh : 0 < h)
    (hb : t * log (Nat.card S) ≤
      pair (cadd (u.meter.read (fun i => d (p i))) (Switch.mean T p x))
        (u.meter.read (fun i => s (p i)))) :
    (t-1) * log (Nat.card S) - log (Nat.card S) / (2*h) ≤
      increment (T.phi (fun v => subtract u.meter p (u.meter.read (fun i => x v (p i)))))
        (u.meter.read (fun i => d (p i))) (u.meter.read (fun i => s (p i))) h := by
  have h1 := Switch.prefix_finite hds hh _ hb
  have h2 := two_way hw T.law p (fun v => u.meter.read (fun i => x v (p i)))
    (fun v => u.meter.ch_read (hx v) (Switch.depends p _))
  have h3 := complement_pair u.meter p (u.meter.ch_read (r := fun i => d (p i))
    hds.fst (Switch.depends p d))
  have h4 := complement_pair u.meter p (u.meter.ch_read (r := fun i => s (p i))
    hds.snd (Switch.depends p s))
  have h5 := increment_shift (B := Switch.mean T p x) (V := neg u.meter p.bits)
    h2.1 h2.2 _ _ h3 h4 h
  rw [u.meter.pair_read p.balanced hds.snd (fun _ _ e => congrArg s e),
    u.normalized,one_mul] at h5
  exact le_trans (by linarith only [h1]) h5

end
end Polar
end Tame
