module
public import Tame.Switch
public import OAI.NumberTheory.ShaFiniteness.Tensor.Interface
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockAlgebra

@[expose] public section

/-! Disjoint mean and controlled symmetries at the actual tensorized site. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv
namespace Tame.Switch
noncomputable section
variable {P Z D : Type*} {V F : Type} [Fintype V] {w : V → ℝ}
  [FlagTheory.{1}] {u : Ops.Site w F} (T : TensorModel u)

omit [FlagTheory] in
theorem depends (p : Reg P) (a : P → D) :
    DependsOn (fun i => a (p i)) p.bits :=
  fun _ _ h => congrArg a (p.dep h)

def mean (p : Reg P) (x : V → P → D) : u.X :=
  T.phi (fun v => u.meter.read (fun i => x v (p i)))

variable {p : Reg P} {x : V → P → D} {z : Reg Z}
  (d : Disjoint p.bits z.bits) (hx : ∀ v, Balanced (fun i => x v (p i)))

include hx in
theorem mean_on : T.block.On p.bits (mean T p x) :=
  T.phi_on (fun v => u.meter.ch_read (hx v) (depends p _))

theorem mean_len (p : Reg P) (x : V → P → D) : len (mean T p x) = 0 := by
  unfold mean
  rw [T.law.trace]
  simp

include hx d in
theorem mean_add (t : ℝ) :
    T.phi (fun v => cadd (u.meter.read (fun i => x v (p i))) (dil t (u.meter.read z))) =
    cadd (mean T p x) (dil t (u.meter.read z)) := by
  have ht := T.phi_add (Finset.disjoint_coe.mpr d)
    (x := fun v => u.meter.read (fun i => x v (p i))) (y := fun _ => dil t (u.meter.read z))
    (fun v => u.meter.ch_read (hx v) (depends p _))
    (fun _ => (u.meter.ch_read z.balanced z.dep).dil t)
  have h' : T.phi (fun _ => dil t (u.meter.read z)) = dil t (u.meter.read z) := by
    obtain ⟨c,_,hc⟩ := (u.meter.ch_read z.balanced z.dep).dil t
    rw [← hc]
    exact T.law.diag c
  exact ht.trans (congrArg (cadd (mean T p x)) h')

include hx in
theorem mean_fixed (d : Disjoint p.bits z.bits) (f : P → Perm Z) :
    u.meter.act (turn (p.prod z d) f) (mean T p x) = mean T p x := by
  unfold mean
  rw [← T.law.act]
  exact congrArg T.phi (funext fun v => fixes_base _ (p.prod z d) (x v) f (hx v))

include hx in
theorem mean_segment (d : Disjoint p.bits z.bits) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (f : P → Perm Z) (hf : ∀ v i j, x v i = x v j → f i = f j) :
    u.meter.act (turn (p.prod z d) f) (cadd (mean T p x) (dil t (u.meter.read z))) =
      cadd (mean T p x) (dil t (u.meter.read z)) := by
  rw [← mean_add T d hx, ← T.law.act]
  refine congrArg T.phi (funext fun v => ?_)
  exact fixes_segment_read _ (p.prod z d) (x v) f (hf v)
    ((hx v).prod z.balanced (depends p _) z.dep (Finset.disjoint_coe.mpr d)) ht ht'

end
end Tame.Switch
