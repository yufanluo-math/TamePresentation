module
public import Tame.Prefixes

@[expose] public section

/-! The unscaled path and its exact increments, in the flag cone. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Prefix
noncomputable section
variable {D Y X : Type*} {N : ℕ} [Flags X] (m : Meter X)
  (d : TapeBits → D) (s : TapeBits → Fin N → Y)

def path (h : ℝ) (n : ℕ) : X :=
  cadd (dil h (m.read d)) (m.read (fun i => first n (s i)))

theorem path_zero (h : ℝ) : path m d s h 0 = dil h (m.read d) := by
  have : IsEmpty (Under N 0) := ⟨fun i => Nat.not_lt_zero _ i.property⟩
  rw [path,m.read_subsingleton (fun i => first 0 (s i)),cadd_zero]

variable {d s} [AddCommGroup Y] (hb : Balanced (fun i => (d i,s i)))

include hb in
theorem path_last (h : ℝ) : path m d s h N = cadd (dil h (m.read d)) (m.read s) := by
  unfold path
  congr 1
  apply m.read_congr (first_balanced hb N).snd hb.snd
  intro i j
  exact ⟨fun e => funext fun a => congrFun e ⟨a,a.isLt⟩,congrArg (first N)⟩

include hb in
theorem rotates_first (a : Fin N) :
    Rotates (m.read d) (m.read (fun i => first a.val (s i))) (m.read (fun i => s i a)) := by
  have h := joint_balanced hb a
  have h' : Balanced (fun i => (d i,s i a)) :=
    lift_joint d s hb (fun v => v a) (fun y => ⟨fun _ => y,rfl⟩) (fun _ _ => rfl)
  rw [Rotates,← m.read_prod (r := d) (s := fun i => first a.val (s i)) (first_balanced hb a.val),
    m.pair_read_zero (r := fun i => (d i,first a.val (s i))) (s := fun i => s i a) h,
    m.pair_read_zero (r := d) (s := fun i => s i a) h',
    m.pair_read_zero (r := fun i => first a.val (s i)) (s := fun i => s i a) (joined hb a),
    add_zero]

include hb in
theorem path_succ (h : ℝ) (a : Fin N) :
    path m d s h (a.val+1) = cadd (path m d s h a.val) (m.read (fun i => s i a)) := by
  have he := m.read_congr (first_balanced hb (a.val+1)).snd (joined hb a)
    (fun i j => join_iff a (s i) (s j))
  have hr := (((rotates_first m hb a).cycle.dil h).cycle.cycle).assoc
  unfold path
  rw [hr,he,m.read_prod (r := fun i => first a.val (s i)) (s := fun i => s i a) (joined hb a)]

include hb in
theorem path_length (h : ℝ) :
    dist (path m d s h N) (path m d s h 0) = size (m.read s) := by
  rw [path_last m hb,path_zero,dist_cadd_left]

end
end Tame.Prefix
