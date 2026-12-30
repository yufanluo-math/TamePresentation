module
public import Harbater.Orientations
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.PairInputs

@[expose] public noncomputable section
namespace Harbater.Window
open OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Limits
open BSD BSD.SharedCat BSD.P2
open scoped Classical Cut ENNReal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [local instance 2000] Preorder.smallCategory
attribute [local instance] Abelian.hasFiniteBiproducts

open Log P3 P3.CoeffMod Realization Box Rect Subobject
open Probe Probe.Stone PairSheet
variable {R : Realization} {k : Bool ↪ ℝ} {m : ℕ} [NeZero m]
  {D : Pole × Pole} {U : R.sat.C}
open Tame
variable [R.World] {E : Level} {i j : Bool} {n : ℕ}
variable {S : Support} {V : Cut Pole} {b c d : Paint E} {p t : Cut ℝ}
variable {s : Finset E.G} {r : Cut ℝ} {f g : s → ℚ} {a : ℚ}
variable {δ : ℚ} {D' : Pole × Pole}
variable {xs : E.G → R.B.up.L U (cyc m)} {W : Place E → Cut Pole}
variable {T : Finset Nat.Primes} {U' U'' : R.sat.C}
variable {ys : Tags R U m E T} {d : Option T → Cut ℝ}

open Real
variable {A : ℝ}

variable {G C : Type} [Group G] (z : Labels E.G G C (Points E T)) (e : G ≃ (cyc m))

def encX (x : R.B.up.L U C) (g : E.G) : R.B.up.L U (cyc m) := x.map (e ∘ z.X g)

def encY (x : R.B.up.L U C) : Tags R U m E T := fun p w => x.map (e ∘ z.Y p w)

omit [R.World] [NeZero m] in
lemma coded (x : R.B.up.L U C) : Links (encX z e x) (encY z e x) where
  local_eq p w g l he u v hx hy := by
    have h : g • w = l • w := Subtype.ext he
    have ax : z.X g (x u) = z.X g (x v) := e.injective hx
    have ay : z.Y p w (x u) = z.Y p w (x v) := e.injective hy
    apply congrArg e
    change z.X l (x u) = z.X l (x v)
    rw [z.recover p l g w h (x u),z.recover p l g w h (x v),ax,ay]
  arch_eq w g u v hx hy := by
    let a := atInfinity E T (g⁻¹ • w)
    have eq : g • a = atInfinity E T w := by
      unfold a
      rw [atInfinity_smul,smul_inv_smul]
    have ax : z.X g (x u) = z.X g (x v) := e.injective hx
    have ay : z.Y none a (x u) = z.Y none a (x v) := e.injective hy
    apply congrArg e
    change z.Y none (atInfinity E T w) (x u) = z.Y none (atInfinity E T w) (x v)
    rw [← eq,z.step,z.step,ax,ay]

omit [R.World] [NeZero m] in
lemma decode (x : R.B.up.L U C) (a : U' ⟶ U)
    (h : ∀ w : IPlace E, R.q.up.read (R.B.up.pull a (encY z e x none (atInfinity E T w)))) :
    R.q.up.read (R.B.up.pull a x) := by
  intro u v hv
  apply z.from_values none Classical.ofNonempty
  intro t
  obtain ⟨w,rfl⟩ := atInfinity_surj E T t
  exact e.injective (h w u v hv)

include z e in
lemma price_labels (hb : R.b = 1) (hm : 1 < m)
    (cfg : ∀ i j, i ≠ j → Setup E i j n V W)
    (hA : 1 ≤ A) (ha : PlainMargin A) (hn : 0 < n)
    (grow : Grows R k m E n) (suf : Sufficient E V d) (ht : startDepth n ≤ d none)
    (x : R.B.up.L U C) (hx : (R.field (R.pairWindow k refBox)).read x) :
    R.q.up.price x ≤ ENNReal.ofReal
      ((2*(∑ p, (d p).val)+2*(A*(A+1)*exp (2*(n:ℝ))))*testLog m) := by
  have hX : ∀ g, fits k refBox (encX z e x g) := fun g => hx.map _
  have hY : Inside k (encY z e x) := fun _ _ => hx.map _
  exact (Probe.cost_mono fun a => decode z e x a).trans
    (pay_quiet hb hm cfg hA ha hn grow suf ht hX hY (coded z e x))

#print axioms price_labels

include z e in
lemma entropy_labels [Finite C] [Nonempty C] (hb : R.b = 1) (hm : 1 < m)
    (cfg : ∀ i j, i ≠ j → Setup E i j n V W)
    (hA : 1 ≤ A) (ha : PlainMargin A) (hn : 0 < n)
    (grow : Grows R k m E n) (suf : Sufficient E V d) (ht : startDepth n ≤ d none) :
    log (Nat.card C) ≤ (2*(∑ p, (d p).val)+2*(A*(A+1)*exp (2*(n:ℝ))))*testLog m := by
  have h := (R.field (R.pairWindow k refBox)).info_le R.q.up
    (fun _ x => price_labels z e hb hm cfg hA ha hn grow suf ht x)
  have unit : R.vol (R.pairWindow k refBox) = 1 := by
    rw [R.vol_volume,R.volume_pairWindow,factor_bool,R.mass_ref,hb]
    simp [refBox]
  rw [(R.field_width _).info_eq,unit,one_mul] at h
  have hA' : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hlog := testLog_pos m
  have hd : 0 ≤ ∑ p, (d p).val := Finset.sum_nonneg fun p _ => (d p).prop
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

#print axioms entropy_labels

end Harbater.Window
