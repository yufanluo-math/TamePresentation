module
public import Tame.ShortLink

@[expose] public section

/-! The two branches may use different reduction maps but must be
compared to the same second flag. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Terminal Real
namespace Tame.Aux
noncomputable section
variable [TapeTheory] {D : Script} {p : Nat.Primes} (M : Model D)
  (E : Bool → StageEvent D p) (q : Nat.Primes) {d P : ℝ}

theorem remove_prefix (hd : 0 < d) (hp : 0 < P) (B A : M.State) (x : Bool → M.State)
    (hB : ∀ b i, i ∈ (E b).ev → M.meter.act ((E b).gate i) B = B)
    (hA : ∀ b i, i ∈ (E b).ev → M.meter.act ((E b).gate i) A = A)
    (hx : ∀ b i, i ∈ (E b).ev → M.meter.act ((E b).gate i) (x b) = x false)
    (ht : ∀ b, dist (x b) (trim A (x b)) ≤ tail)
    {Z W : F (M.V d).obj.Cut} (hz : SimpleOn {z | (M.V d).Good z} Z)
    (hw : SimpleOn {z | (M.V d).Good z} W)
    (hn : dist Z (digit M.toFS d q B) ≤ √d/2)
    (hc : ∀ b, ((E b).probe M.toCabinet d hp).link.cost Z W ≤ d / 10^100) :
    |pair Z (digit M.toFS d q (x true)) - pair Z (digit M.toFS d q (x false))| ≤
      d * (1/1000) := by
  let R := digit M.toFS d q
  let U := shift (R A) (-cutoff)
  let C := fun b => trim A (x b)
  have c (b : Bool) : |(pair Z (R (C b)) - pair Z U) -
      (pair W (R (C false)) - pair W U)| ≤ width * (d / 10^100) :=
    ((trim_link M (E b) q hd hp A (x b) _ (hA b) (hx b)).bound hz hw).trans
      (mul_le_mul_of_nonneg_left (hc b) width_pos.le)
  obtain ⟨i,hi⟩ := (E true).nonempty
  have h (z z' : M.State) (he : M.meter.act ((E true).gate i) z = z') :
      pair (R B) (R z') = pair (R B) (R z) := by
    have hr := digit_action M q hd ((E true).gate i) B z
    rw [hB true i hi,he] at hr
    exact hr
  have h1 := h _ _ (hx true i hi)
  have h2 : pair (R B) (R (C false)) = pair (R B) (R (C true)) :=
    h _ _ (by rw [show C true = trim A (x true) from rfl,act_trim,hA true i hi,hx true i hi])
  have h0 := residual M q hd B (x false) (C false) hn (ht false)
  have h3 := residual M q hd B (x true) (C true) hn (ht true)
  dsimp only at h0 h3
  rw [cross_eq] at h0 h3
  unfold R at h1 h2
  rw [h1,h2] at h0
  exact account hd le_rfl (c false) (c true) h0 h3

end
end Tame.Aux
