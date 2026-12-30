module
public import Tame.PacketMean

@[expose] public section

/-! Prefixes of a jointly uniform list and their successive readings. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv
namespace Tame.Prefix
noncomputable section
variable {D Y : Type*} {N : ℕ}
abbrev Under (N n : ℕ) := {i : Fin N // i.val < n}

def first (n : ℕ) (s : Fin N → Y) : Under N n → Y := fun a => s a.val

variable [AddCommGroup Y]

theorem lift_joint {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (d : TapeBits → D) (s : TapeBits → A) (h : Balanced (fun i => (d i,s i)))
    (p : A → B) (hp : Function.Surjective p) (ha : ∀ a b, p (a+b) = p a + p b) :
    Balanced (fun i => (d i,p (s i))) := by
  classical
  apply h.map_symm (fun a => (a.1,p a.2))
  rintro ⟨x,b⟩ ⟨y,c⟩
  obtain ⟨z,hz⟩ := hp (c-b)
  refine ⟨prodCongr (swap x y) (Switch.addKey z),?_⟩
  rintro ⟨v,a⟩
  change (v,p a) = (x,b) ↔ (swap x y v,p (a+z)) = (y,c)
  rw [Prod.mk.injEq,Prod.mk.injEq,ha,hz]
  have e : p a + (c-b) = c ↔ p a = b := by
    rw [← eq_sub_iff_add_eq,sub_sub_cancel]
  rw [e,← (swap x y).injective.eq_iff (a := v) (b := x),swap_apply_left]

theorem first_surj (n : ℕ) : Function.Surjective (first (N := N) (Y := Y) n) := by
  intro f
  exact ⟨fun i => if h : i.val < n then f ⟨i,h⟩ else 0,
    funext fun i => dite_eq_left i.property⟩

omit [AddCommGroup Y] in
theorem joint_surj (a : Fin N) :
    Function.Surjective (fun s : Fin N → Y => (first a.val s,s a)) := by
  rintro ⟨f,b⟩
  exact ⟨fun i => if h : i.val < a.val then f ⟨i,h⟩ else b,
    Prod.ext (funext fun i => dite_eq_left i.property) (dite_eq_right (lt_irrefl _))⟩

variable {d : TapeBits → D} {s : TapeBits → Fin N → Y}

theorem first_balanced (h : Balanced (fun i => (d i,s i))) (n : ℕ) :
    Balanced (fun i => (d i,first n (s i))) :=
  lift_joint d s h _ (first_surj n) (fun _ _ => rfl)

theorem joint_balanced (h : Balanced (fun i => (d i,s i))) (a : Fin N) :
    Balanced (fun i => ((d i,first a.val (s i)),s i a)) :=
  (lift_joint d s h _ (joint_surj a) (fun _ _ => rfl)).equiv (prodAssoc D _ _).symm

theorem joined (h : Balanced (fun i => (d i,s i))) (a : Fin N) :
    Balanced (fun i => (first a.val (s i),s i a)) :=
  (lift_joint d s h _ (joint_surj a) (fun _ _ => rfl)).snd

omit [AddCommGroup Y] in
theorem join_iff (a : Fin N) (x y : Fin N → Y) :
    first (a.val+1) x = first (a.val+1) y ↔ (first a.val x,x a) = (first a.val y,y a) := by
  rw [Prod.mk.injEq]
  constructor
  · exact fun h => ⟨funext fun i => congrFun h ⟨i.val,Nat.lt_succ_of_lt i.property⟩,
      congrFun h ⟨a,Nat.lt_succ_self _⟩⟩
  · rintro ⟨h,ha⟩
    ext ⟨i,hi⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi'|heq
    · exact congrFun h ⟨i,hi'⟩
    · obtain rfl := Fin.ext heq
      exact ha

end
end Tame.Prefix
