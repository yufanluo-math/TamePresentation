module
public import Harbater.Synchronous
public import Mathlib.Basic.Real.Basic

/- The use of finite-function closure in the simultaneous-increment lemma.
   Sensor and rectangle laws are interface hypotheses, not axioms. -/

@[expose] public section

namespace Harbater
set_option autoImplicit false

section Approximation
variable {L : Type*} [Lattice L]

structure Rank (L : Type*) [Lattice L] where
  len : L → ℝ
  strict : StrictMono len
  valuation (a b : L) : len (a ⊔ b) + len (a ⊓ b) = len a + len b

namespace Rank
variable (r : Rank L)

lemma capGrowth {a b : L} (h : a ≤ b) (v : L) :
    r.len (b ⊓ v) - r.len (a ⊓ v) ≤ r.len b - r.len a := by
  have le := r.strict.monotone (sup_le_sup h (le_refl v))
  linarith [r.valuation a v,r.valuation b v]

lemma joinGrowth {a b : L} (h : a ≤ b) (v : L) :
    r.len (b ⊔ v) - r.len (a ⊔ v) ≤ r.len b - r.len a := by
  have le := r.strict.monotone (inf_le_inf h (le_refl v))
  linarith [r.valuation a v,r.valuation b v]

/-- Approximation in rank suffices to pass through a meet and a join.
No distributivity of the ambient lattice is used. -/
lemma squeeze {S : Set (ℚ → L)} {s : ℚ} {a x v u : L}
    (cover : ∀ f ∈ S, a ≤ f s)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ f ∈ S, r.len (f s) < r.len a + ε)
    (hx : ∀ f ∈ S, x ≤ (f s ⊓ v) ⊔ u) :
    x ≤ (a ⊓ v) ⊔ u := by
  by_contra hn
  let y := (a ⊓ v) ⊔ u
  have hlt : y < y ⊔ x :=
    lt_of_le_of_ne le_sup_left (fun e => hn (show x ≤ y from le_sup_right.trans e.ge))
  obtain ⟨f,hf,hcheap⟩ := approx _ (sub_pos.mpr (r.strict hlt))
  have h := cover f hf
  have hy : y ⊔ x ≤ (f s ⊓ v) ⊔ u :=
    sup_le (sup_le_sup (inf_le_inf h le_rfl) le_rfl) (hx f hf)
  have h1 := r.strict.monotone hy
  have h2 := r.joinGrowth (inf_le_inf h (le_refl v)) u
  have h3 := r.capGrowth h v
  unfold y at hcheap h1
  linarith

end Rank
end Approximation

abbrev Ratio := {s : ℚ // 0 < s ∧ s < 1}

section Transfer
variable {L I : Type*} [CompleteLattice L] [IsModularLattice L] [DecidableEq I]

def sumLayer (F H : ℚ → L) : L :=
  ⨅ s : Ratio, F s.val ⊔ H (1-s.val)

def atWeight (f : I → ℚ) (s : ℚ) : I → ℚ := fun i => s * f i

/-- Only levels on [0,1] are relevant. A sensor is the restriction to
that interval of a nonnegative finite expression in the rectangle. -/
structure Readings (C : Cuts I L) (X : I → L) (r : Rank L) where
  sensor : (ℚ → L) → Prop
  readable : L → Prop
  pin : sensor (fun s => C.U (12*s))
  shiftedMeet : ∀ F H, sensor F → sensor H → ∀ d, 0 < d → d < 1 →
    sensor (fun s => F s ⊓ H (Cuts.clip d s))
  addition : ∀ F H, sensor F → sensor H → readable (sumLayer F H)
  recovery : ∀ (i j : I) R, readable R → X i ≤ R → C.U 12 ≤ R → X j ≤ R
  family : ∀ f : I → ℚ, level I 0 ≤ f → f ≤ level I 1 →
    ∃ S : Set (ℚ → L), (∀ F ∈ S, sensor F) ∧
      (∀ F ∈ S, ∀ s : ℚ, 0 ≤ s → s ≤ 1 → C.Z (atWeight f s) ≤ F s) ∧
      (∀ s : ℚ, 0 ≤ s → s ≤ 1 → ∀ ε : ℝ, 0 < ε →
        ∃ F ∈ S, r.len (F s) < r.len (C.Z (atWeight f s)) + ε)

namespace Readings
variable {C : Cuts I L} {X : I → L} {r : Rank L}

omit [IsModularLattice L] in
lemma decompose (C : Cuts I L) (i : I) {s a : ℚ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    C.Z (face i a s) =
      C.Z (atWeight (face i 0 1) s) ⊓ C.Z (atWeight (face i 1 0) a) := by
  have heq : face i a s = atWeight (face i 0 1) s ⊔ atWeight (face i 1 0) a := by
    ext j
    simp only [Pi.sup_apply,atWeight,face]
    split
    · simp [sup_eq_left.mpr hs]
    · simp [sup_eq_right.mpr ha]
  rw [heq]
  apply C.meet
  all_goals intro j; simp only [atWeight,level,face]; split <;> linarith

omit [IsModularLattice L] in
theorem transfer (R : Readings C X r) : C.Transfer X := by
  intro i j d hd hd' h t ht ht'
  have hb : level I 0 ≤ face i 0 1 := by
    intro k; simp only [level,face]; split <;> linarith
  have hb' : face i 0 1 ≤ level I 1 := by
    intro k; simp only [level,face]; split <;> linarith
  have hc : level I 0 ≤ face i 1 0 := by
    intro k; simp only [level,face]; split <;> linarith
  have hc' : face i 1 0 ≤ level I 1 := by
    intro k; simp only [level,face]; split <;> linarith
  obtain ⟨S,fs,cs,ap⟩ := R.family (face i 0 1) hb hb'
  obtain ⟨T,ft,ct,aq⟩ := R.family (face i 1 0) hc hc'
  have clip1 (s : ℚ) (hs : s ≤ 1) : Cuts.clip d s ≤ 1 :=
    max_le (by norm_num) (by linarith)
  have clip0 (s : ℚ) : 0 ≤ Cuts.clip d s := le_max_left _ _
  unfold Cuts.V
  rw [decompose C i ht.le ht'.le (clip0 t) (clip1 t ht'.le)]
  refine r.squeeze (fun F hF => cs F hF t ht.le ht'.le) (ap t ht.le ht'.le) ?_
  intro F hF
  rw [inf_comm]
  refine r.squeeze (fun H hH => ct H hH _ (clip0 t) (clip1 t ht'.le))
    (aq _ (clip0 t) (clip1 t ht'.le)) ?_
  intro H hH
  let B := fun s => F s ⊓ H (Cuts.clip d s)
  let P := fun s => C.U (12*s)
  have hread : R.readable (sumLayer B P) :=
    R.addition B P (R.shiftedMeet F H (fs F hF) (ft H hH) d hd hd') R.pin
  have hi : X i ≤ sumLayer B P := by
    apply le_iInf
    rintro ⟨s,hs,hs'⟩
    have hh := h s hs hs'
    unfold Cuts.V at hh
    rw [decompose C i hs.le hs'.le (clip0 s) (clip1 s hs'.le)] at hh
    exact hh.trans (sup_le_sup (inf_le_inf (cs F hF s hs.le hs'.le)
      (ct H hH _ (clip0 s) (clip1 s hs'.le))) le_rfl)
  have hp : C.U 12 ≤ sumLayer B P := by
    apply le_iInf
    rintro ⟨s,hs,_⟩
    exact le_sup_of_le_right (C.antiU (show 12*(1-s) ≤ 12 by linarith))
  have hj := R.recovery i j _ hread hi hp
  rw [inf_comm]
  exact hj.trans (iInf_le (fun s : Ratio => B s.val ⊔ P (1-s.val)) ⟨t,ht,ht'⟩)

/-- The synchronous implication, now with Transfer derived. -/
theorem increment [Fintype I] [Nonempty I] (R : Readings C X r)
    (start : ∀ i, X i ≤ C.Z (face i 0 1)) (g : I)
    (δ : ℚ) (m : ℕ) (hd : 0 < δ) (hm : ((m : ℚ)+1)*δ = 1) (target : L)
    (last : C.Z (face g (1-δ) 1) ≤ target)
    (splitNew : ∀ t : ℚ, 0 ≤ t → t ≤ 1-δ →
      C.Z (face g t 1) ⊓ C.U (1-t) ≤ target) :
    X g ≤ target :=
  C.synchronous X start R.transfer g δ m hd hm target last splitNew

end Readings
end Transfer

#print axioms Rank.squeeze
#print axioms Readings.transfer
#print axioms Readings.increment
end Harbater
