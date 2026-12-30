module
public import Tame.PrefixPath

@[expose] public section

/-! Exact removal of a fresh independent letter after a controlled shift. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv
namespace Tame
namespace Prefix
open Polar Switch
noncomputable section
variable {P D Y : Type*} [AddCommGroup Y] {N : ℕ}
  {V F : Type} [Fintype V] {w : V → ℝ} [FlagTheory.{1}]
  {u : Ops.Site w F} (T : TensorModel u)
  {p : Reg P} {y : Reg Y} (h : Disjoint p.bits y.bits)

include h in
theorem masked (a : P → Y) :
    Balanced (fun i => a (p i) + y i) ∧
    u.meter.act (turn (p.prod y h) (fun j => addKey (a j)))
      (u.meter.read (fun i => a (p i) + y i)) = u.meter.read y := by
  let g := turn (p.prod y h) (fun j => addKey (a j))
  have he : (fun i => y (g i)) = (fun i => a (p i) + y i) := by
    funext i
    exact (congrArg Prod.snd (turn_apply (p.prod y h) (fun j => addKey (a j)) i)).trans
      (add_comm (y i) (a (p i)))
  have hb := y.balanced.gate g
  rw [he] at hb
  refine ⟨hb, u.meter.act_read _ hb y.balanced ?_⟩
  intro i j
  change _ ↔ y (g i) = y (g j)
  rw [congrFun he i,congrFun he j]

variable {d : P → D} {s : P → Fin N → Y}
  (hb : Balanced (fun i => (d (p i),s (p i))))

include hb in
theorem path_on (r : ℝ) (n : ℕ) :
    T.block.On p.bits (path u.meter (fun i => d (p i)) (fun i => s (p i)) r n) :=
  ((T.ch_on (u.meter.ch_read hb.fst (depends p d))).dil r).cadd
    (T.ch_on (u.meter.ch_read (first_balanced hb n).snd (depends p (fun b => first n (s b)))))

include hb in
theorem path_fixed (r : ℝ) (n : ℕ) (f : P → Perm Y) :
    u.meter.act (turn (p.prod y h) f)
      (path u.meter (fun i => d (p i)) (fun i => s (p i)) r n) =
      path u.meter (fun i => d (p i)) (fun i => s (p i)) r n := by
  rw [path,act_add,act_scale]
  exact congrArg₂ (fun a b => cadd (dil r a) b)
    (fixes_base u.meter (p.prod y h) d f hb.fst)
    (fixes_base u.meter (p.prod y h) (fun b => first n (s b)) f (first_balanced hb n).snd)

include T h hb in
theorem cancel (r : ℝ) (a : Fin N) :
    let b := path u.meter (fun i => d (p i)) (fun i => s (p i)) r a.val
    cadd (cadd b (u.meter.read (fun i => s (p i) a + y i))) (neg u.meter y.bits) = b := by
  intro b
  have hr := T.block.rotates (Finset.disjoint_coe.mpr h).symm
    (T.ch_on (u.meter.ch_read y.balanced y.dep)) (T.ch_on (neg_ch u.meter y.bits))
    (path_on T hb r a.val)
  let f := fun i => addKey (s i a)
  have hg : u.meter.act (turn (p.prod y h) f) b = b := path_fixed (u := u) h hb r _ f
  apply (isometry_gateAct u.meter.action (turn (p.prod y h) f)).injective
  change u.meter.act (turn (p.prod y h) f) (cadd (cadd b _) _) = u.meter.act (turn (p.prod y h) f) b
  rw [act_add,act_add,hg,turn_neg]
  have hx := (masked (u := u) h (fun i => s i a)).2
  change u.meter.act (turn (p.prod y h) f) (u.meter.read (fun i => s (p i) a + y i)) = _ at hx
  rw [hx]
  exact hr.cycle.cycle.assoc.trans (by rw [read_neg,cadd_zero])

end
end Prefix
end Tame
