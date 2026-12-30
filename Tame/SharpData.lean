module
public import Tame.SharpPacking

@[expose] public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Equiv Real
namespace Tame.Column
noncomputable section

open ProbabilityTheory
variable {V F I : Type} [Fintype V] {w : V → ℝ} [FlagTheory.{1}]
  {s : Ops.Site w F} (T : TensorModel s) (m : ℕ)

/-- A fixed, normalized collection of rays. Its definition is independent
of the accuracy parameter. -/
structure Readings (I : Type) where
  x : V → Option I → s.X
  center (v c) : len (x v c) = 0
  gaussian (v c) : ∃ W : NNReal, displ 0 (x v c) = gaussianReal 0 W
  diff (v i) : displ (x v none) (x v (some i)) = gaussianReal 0 1
  radius (i : I) : dist (T.phi (fun v => x v none)) (T.phi (fun v => x v (some i))) = 1
  width (v) : Nat.card (Set.range (fun i => x v (some i))) ≤ m
  bits : ℕ → Set ℕ
  disj : Pairwise (fun i j => Disjoint (bits i) (bits j))
  copy : ℕ → Gate
  ch (j v c) : s.meter.Ch (bits j) (s.meter.act (copy j) (x v c))

variable {T m}

omit [FlagTheory] in
theorem alphabet {Y Γ : Type*} [Finite Γ] [Finite I] [Nonempty I]
    (f : I → Y) (h : Nat.card (Set.range f) ≤ m) (hg : m ≤ Nat.card Γ) :
    ∃ (code : I → Γ) (back : Γ → I) (dict : Fin m → Γ),
      (∀ i, f (back (code i)) = f i) ∧ (∀ i, ∃ a, dict a = code i) := by
  classical
  let _ := Fintype.ofFinite Γ
  let _ := Fintype.ofFinite (Set.range f)
  obtain ⟨a⟩ : Nonempty (Set.range f ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using h)
  obtain ⟨b⟩ : Nonempty (Fin m ↪ Γ) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using hg)
  let e := a.trans b
  let r : I → Set.range f := Set.rangeFactorization f
  have s : Function.Surjective r := Set.rangeFactorization_surjective
  refine ⟨fun i => e (r i),fun t => Function.surjInv s (Function.invFun e t),b,?_,
    fun i => ⟨a (r i),rfl⟩⟩
  intro i
  dsimp only
  rw [Function.leftInverse_invFun e.injective (r i)]
  exact congrArg Subtype.val (Function.surjInv_eq s (r i))

namespace Readings
variable [Fintype I] [Nonempty I] (R : Readings T m I)

def ray (i : Option I) := T.phi (fun v => R.x v i)

omit [Nonempty I] in
theorem variance : ∃ B : ℝ, ∀ v c, ∃ W : NNReal, (W:ℝ) ≤ B ∧
    displ 0 (R.x v c) = gaussianReal 0 W := by
  choose W hW using R.gaussian
  obtain ⟨B,hB⟩ := Set.finite_range (fun t : V × Option I => (W t.1 t.2 : ℝ)) |>.bddAbove
  exact ⟨B,fun v c => ⟨W v c, hB ⟨(v,c),rfl⟩, hW v c⟩⟩

theorem build (p : Param) (hg : m ≤ Nat.card p.Γ)
    (hb : ∀ v c, ∃ W : NNReal, (W:ℝ) ≤ p.P ∧ displ 0 (R.x v c) = gaussianReal 0 W) :
    ∃ (D : Edge.Stars T p I) (dict : V → Fin m → p.Γ),
      (∀ v i, ∃ a, dict v a = D.code v i) ∧ ∀ i, D.ray i = R.ray i := by
  choose code back dict hk hdict using
    fun v => alphabet (fun i => R.x v (some i)) (R.width v) hg
  let y (v) (c : Option p.Γ) := R.x v (c.map (back v))
  have eq (i) : Edge.star T code y i = R.ray i := by
    unfold Edge.star ray
    apply congrArg T.phi
    funext v
    cases i with
    | none => rfl
    | some i => exact hk v i
  exact ⟨{
    code := code
    x := y
    center v c := R.center v _
    gaussian v c := hb v _
    diff v c := R.diff v _
    radius i := by
      rw [eq,eq]
      exact (sub_le_self _ (one_div_pos.mpr (pow_pos p.P_pos _)).le).trans_eq (R.radius i).symm
    bits := R.bits
    disj := R.disj
    copy := R.copy
    ch j v c := R.ch j v _
  }, dict, hdict, eq⟩

end Readings
end
end Tame.Column
