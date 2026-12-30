module
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Order.ModularLattice
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-  The modular-lattice implication used for simultaneous restrictions.
    The input laws are explicit parameters. No arithmetic existence theorem
    is asserted here. Arithmetic indices of the normalized cuts are rational. -/

@[expose] public section

namespace Harbater
set_option autoImplicit false

section Lattice
variable {L I : Type*} [Lattice L] [IsModularLattice L]

lemma cross {a b d e : L} (hdb : d ≤ b) (hea : e ≤ a) :
    (a ⊔ d) ⊓ (b ⊔ e) ≤ (a ⊓ b) ⊔ (d ⊔ e) := by
  rw [sup_comm a d, sup_inf_assoc_of_le _ (hdb.trans le_sup_left),
      ← inf_sup_assoc_of_le _ hea]
  exact sup_le (le_sup_of_le_right le_sup_left)
    (sup_le le_sup_left (le_sup_of_le_right le_sup_right))

/-- Simultaneous correction without distributivity. -/
lemma commonCorrection [OrderTop L] [OrderBot L]
    (s : Finset I) (z d : I → L) {y : L}
    (hy : ∀ i ∈ s, y ≤ z i ⊔ d i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d i ≤ z j) :
    y ≤ s.inf z ⊔ s.sup d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ho' : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → d j ≤ z k :=
      fun j hj k hk => ho j (Finset.mem_insert_of_mem hj)
      k (Finset.mem_insert_of_mem hk)
    have h := ih (fun j hj => hy j (Finset.mem_insert_of_mem hj)) ho'
    have hleft : d i ≤ s.inf z :=
      Finset.le_inf fun j hj => ho i (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) (by rintro rfl; contradiction)
    have hright : s.sup d ≤ z i :=
      Finset.sup_le fun j hj => ho j (Finset.mem_insert_of_mem hj) i
        (Finset.mem_insert_self _ _) (by rintro rfl; contradiction)
    rw [Finset.inf_insert, Finset.sup_insert]
    exact (le_inf (hy i (Finset.mem_insert_self _ _)) h).trans (cross hleft hright)

lemma localCorrection {c x u z d : L} (hz : z ≤ c)
    (hx : x ≤ z ⊔ u) (hc : c ⊓ u ≤ z ⊔ d) : x ⊓ c ≤ z ⊔ d := by
  apply (inf_le_inf_right c hx).trans
  rw [sup_inf_assoc_of_le _ hz, inf_comm u c]
  exact sup_le le_sup_left hc

lemma splitBase {x c u r : L} (h : x ≤ c ⊔ u)
    (hu : u ≤ r) (hx : (x ⊔ u) ⊓ c ≤ r) : x ≤ r := by
  refine (le_inf (show x ≤ x ⊔ u from le_sup_left) h).trans ?_
  rw [← inf_sup_assoc_of_le _ (show u ≤ x ⊔ u from le_sup_right)]
  exact sup_le hx hu

lemma mergeTwo {x c u v a b : L} (ha : a ≤ c) (hb : b ≤ c) (hu : u ≤ v)
    (hxa : x ≤ a ⊔ u) (hxb : x ≤ b ⊔ u)
    (h1 : c ⊓ u ≤ a ⊔ (b ⊓ v)) (h2 : c ⊓ u ≤ b ⊔ (a ⊓ v)) :
    x ≤ (a ⊓ b) ⊔ v := by
  refine splitBase (hxa.trans (sup_le_sup ha le_rfl)) (hu.trans le_sup_right) ?_
  have h := le_inf (localCorrection ha (sup_le hxa le_sup_right) h1)
    (localCorrection hb (sup_le hxb le_sup_right) h2)
  exact (h.trans (cross inf_le_left inf_le_left)).trans
    (sup_le_sup le_rfl (sup_le inf_le_right inf_le_right))

lemma mergeMany [OrderTop L] [OrderBot L] (s : Finset I) (z d : I → L) {c x u v : L}
    (h0 : x ≤ c ⊔ u) (hu : u ≤ v)
    (hz : ∀ i ∈ s, z i ≤ c)
    (hx : ∀ i ∈ s, x ≤ z i ⊔ u)
    (hcut : ∀ i ∈ s, c ⊓ u ≤ z i ⊔ d i)
    (hv : ∀ i ∈ s, d i ≤ v)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d i ≤ z j) :
    x ≤ s.inf z ⊔ v := by
  refine splitBase h0 (hu.trans le_sup_right) ?_
  have h := commonCorrection s z d
    (fun i hi => localCorrection (hz i hi) (sup_le (hx i hi) le_sup_right) (hcut i hi)) ho
  exact h.trans (sup_le_sup le_rfl (Finset.sup_le hv))

/-- Telescope in a modular lattice. The errors are retained in the
smallest available pole filtration until the next step. -/
lemma telescope (x target : L) (z u : ℕ → L) (m : ℕ)
    (h0 : x ≤ z 0) (hf : z m ≤ target)
    (hx : ∀ k, k < m → x ≤ z (k+1) ⊔ u (k+1))
    (hz : ∀ k, k < m → z (k+1) ≤ z k)
    (hu : ∀ k, k < m → u k ≤ u (k+1))
    (hs : ∀ k, k < m → z k ⊓ u (k+1) ≤ target) : x ≤ target := by
  have step : ∀ k, k ≤ m → x ≤ z k ⊔ (target ⊓ u k) := by
    intro k
    induction k with
    | zero => exact fun _ => h0.trans le_sup_left
    | succ k ih =>
      intro hk
      have hkm : k < m := hk
      have h := le_inf (ih hkm.le) (hx k hkm)
      refine h.trans ?_
      have hd : target ⊓ u k ≤ z (k+1) ⊔ u (k+1) :=
        (inf_le_right.trans (hu k hkm)).trans le_sup_right
      rw [sup_comm (z k), sup_inf_assoc_of_le _ hd, sup_comm (z (k+1)),
        ← inf_sup_assoc_of_le _ (hz k hkm)]
      exact sup_le (le_sup_of_le_right (inf_le_inf le_rfl (hu k hkm)))
        (sup_le (le_sup_of_le_right (le_inf (hs k hkm) inf_le_right)) le_sup_left)
  exact (step m le_rfl).trans (sup_le hf inf_le_left)

end Lattice

section Profiles
variable {L I : Type*} [Lattice L] [IsModularLattice L]

/-- All coordinates of the normalized old profile except one
are at level a. The distinguished one is at b. -/
def face [DecidableEq I] (i : I) (a b : ℚ) : I → ℚ :=
  fun j => if j = i then b else a

def level (I : Type*) (a : ℚ) : I → ℚ := fun _ => a

variable [DecidableEq I]

@[simp] lemma face_same (i : I) (a : ℚ) : face i a a = level I a := by
  ext; simp [face,level]

/-- Local hypotheses, only for effective levels at most one.
Here Z measures membership in the vanishing subobject for a
normalized vector of old thicknesses, U is the pin filtration. -/
structure Cuts (I L : Type*) [Lattice L] where
  Z : (I → ℚ) → L
  U : ℚ → L
  antiZ : Antitone Z
  antiU : Antitone U
  meet : ∀ f g, level I 0 ≤ f → level I 0 ≤ g →
    f ≤ level I 1 → g ≤ level I 1 → Z (f ⊔ g) = Z f ⊓ Z g
  split : ∀ f g p t, level I 0 ≤ f → level I 0 ≤ g →
    f ≤ level I 1 → g ≤ level I 1 → 0 ≤ p → p+t ≤ 12 → 0 ≤ t →
    (∀ i, f i - g i ≤ t) → (∀ i, g i - f i ≤ t) →
    Z (f ⊓ g) ⊓ U (p+t) ≤ Z f ⊔ (Z g ⊓ U p)

namespace Cuts
variable (C : Cuts I L)
def V (f : I → ℚ) (p : ℚ) : L := C.Z f ⊔ C.U p

omit [IsModularLattice L] [DecidableEq I] in
lemma monoV {f g : I → ℚ} {p q : ℚ} (h : f ≤ g) (h' : p ≤ q) :
    C.V g q ≤ C.V f p := sup_le_sup (C.antiZ h) (C.antiU h')

omit [DecidableEq I] in
lemma binary {x : L} {f g : I → ℚ} {p t : ℚ}
    (hf : level I 0 ≤ f) (hg : level I 0 ≤ g)
    (hf' : f ≤ level I 1) (hg' : g ≤ level I 1)
    (hp : 0 ≤ p) (hpt : p+t ≤ 12) (ht : 0 ≤ t)
    (hfg : ∀ i, f i - g i ≤ t) (hgf : ∀ i, g i - f i ≤ t)
    (hx : x ≤ C.V f (p+t)) (hy : x ≤ C.V g (p+t)) :
    x ≤ C.V (f ⊔ g) p := by
  unfold V
  rw [C.meet f g hf hg hf' hg']
  have r := C.split g f p t hg hf hg' hf' hp hpt ht hgf hfg
  rw [inf_comm g f] at r
  exact mergeTwo (C.antiZ inf_le_left) (C.antiZ inf_le_right)
    (C.antiU (by linarith : p ≤ p+t)) hx hy
    (C.split f g p t hf hg hf' hg' hp hpt ht hfg hgf) r

omit [IsModularLattice L] in
lemma faces [BoundedOrder L] (s : Finset I) (a b : ℚ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) :
    s.Nonempty → s.inf (fun i => C.Z (face i a b)) =
      C.Z (fun j => if j ∈ s then b else a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro _
    rw [Finset.inf_insert]
    rcases s.eq_empty_or_nonempty with he|hne
    · subst s
      simp
      rfl
    rw [ih hne, ← C.meet]
    · congr 1
      ext j
      simp only [Pi.sup_apply,face,Finset.mem_insert]
      by_cases hij : j = i
      · subst j; simp [hi, sup_eq_left.mpr hab]
      · by_cases hj : j ∈ s <;> simp [hij,hj,sup_eq_right.mpr hab]
    all_goals intro j; simp only [face,level]; split <;> linarith

/-- All colors can be merged at once for a single loss b-a. -/
lemma pack [BoundedOrder L] [Fintype I] [Nonempty I] {a b p : ℚ} {x : L}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hp : 0 ≤ p) (hpt : p+(b-a) ≤ 12)
    (hx : ∀ i, x ≤ C.V (face i a b) (p+(b-a))) :
    x ≤ C.V (level I b) p := by
  let f := fun (i : I) => face i a b
  let g : I → I → ℚ := fun i j => if j = i then a else b
  let z := fun i => C.Z (f i)
  let d := fun i => C.Z (g i) ⊓ C.U p
  have hz : ∀ i, z i ≤ C.Z (level I a) := by
    intro i; apply C.antiZ; intro j; simp only [level,f,face]; split <;> linarith
  have hcut (i : I) : C.Z (level I a) ⊓ C.U (p+(b-a)) ≤ z i ⊔ d i := by
    have h : level I a = f i ⊓ g i := by
      ext j; simp only [level, Pi.inf_apply, f,g,face]
      split <;> simp [inf_eq_left.mpr hab, inf_eq_right.mpr hab]
    rw [h]
    apply C.split (f i) (g i) p (b-a)
    all_goals first | assumption | linarith | (intro j; simp only [f,g,face,level]; split <;> linarith)
  have ho (i j : I) (hne : i ≠ j) : d i ≤ z j := by
    apply inf_le_left.trans
    apply C.antiZ
    intro k
    simp only [f,g,face]
    split_ifs with h₁ h₂ <;> first | linarith | grind
  obtain ⟨i⟩ := ‹Nonempty I›
  have h0 := (hx i).trans (sup_le_sup (hz i) le_rfl)
  have out := mergeMany Finset.univ z d h0 (C.antiU (by linarith : p ≤ p+(b-a)))
    (fun j _ => hz j) (fun j _ => hx j) (fun j _ => hcut j)
    (fun _ _ => inf_le_right) (fun j _ k _ h => ho j k h)
  have eq : Finset.univ.inf z = C.Z (level I b) := by
    have E := C.faces Finset.univ a b ha hab hb Finset.univ_nonempty
    simp only [Finset.mem_univ, ite_true] at E
    exact E
  rw [eq] at out
  exact out

end Cuts
end Profiles

lemma fractions (a : ℚ) (ha : 0 ≤ a) : ∃ n : ℕ, (n : ℚ) / a.den = a := by
  refine ⟨a.num.toNat, ?_⟩
  have h : (a.num.toNat : ℚ) = (a.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr ha)
  rw [h, Rat.num_div_den]

lemma grid {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ (e : ℚ) (m n : ℕ), 0 < e ∧ a = m*e ∧ b = n*e := by
  obtain ⟨m,hm⟩ := fractions a ha
  obtain ⟨n,hn⟩ := fractions b hb
  have da : 0 < (a.den : ℚ) := by exact_mod_cast a.den_pos
  have db : 0 < (b.den : ℚ) := by exact_mod_cast b.den_pos
  refine ⟨1 / ((a.den : ℚ) * b.den), m*b.den, n*a.den, by positivity, ?_, ?_⟩
  · rw [Nat.cast_mul]; apply hm.symm.trans
    field_simp
  · rw [Nat.cast_mul]; apply hn.symm.trans
    field_simp


section Interpolation
variable {L I : Type*} [Lattice L] [IsModularLattice L] [DecidableEq I]
namespace Cuts
variable (C : Cuts I L)

def depth (a b : ℚ) := 8*(1-a)-(b-a)

lemma gridStep (i : I) {x : L} {a b e : ℚ}
    (he : 0 < e) (ha : e ≤ a) (hab : a+e ≤ b) (hb : b ≤ 1)
    (h₁ : x ≤ C.V (face i (a-e) b) (depth (a-e) b))
    (h₂ : x ≤ C.V (face i a (b-e)) (depth a (b-e))) :
    x ≤ C.V (face i a b) (depth a b) := by
  have eq : face i a b = face i (a-e) b ⊔ face i a (b-e) := by
    ext j
    simp only [face,Pi.sup_apply]
    split
    · exact (sup_eq_left.mpr (by linarith)).symm
    · exact (sup_eq_right.mpr (by linarith)).symm
  rw [eq]
  refine C.binary (t := e) ?_ ?_ ?_ ?_ ?_ ?_ he.le ?_ ?_
    (h₁.trans (C.monoV le_rfl ?_)) (h₂.trans (C.monoV le_rfl ?_))
  all_goals first | (unfold depth; linarith) | (intro j; simp only [level,face]; split <;> linarith)

/-- On the distinguished color walk from the diagonal up to full thickness. -/
lemma skew (i : I) {x : L} {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (hstart : x ≤ C.Z (face i 0 1))
    (hdiag : ∀ t : ℚ, 0 ≤ t → t ≤ a → x ≤ C.V (level I t) (8*(1-t))) :
    x ≤ C.V (face i a b) (depth a b) := by
  obtain ⟨e,m,n,he,hm,hn⟩ := grid ha (ha.trans hab)
  have diag (v : ℚ) (hv : 0 ≤ v) (hva : v ≤ a) :
      x ≤ C.V (face i v v) (depth v v) := by
    simpa [depth] using hdiag v hv hva
  suffices aux : ∀ p q : ℕ, (p : ℚ)*e ≤ a → p ≤ q → (q : ℚ)*e ≤ 1 →
      x ≤ C.V (face i (p*e) (q*e)) (depth (p*e) (q*e)) by
    have hmn : m ≤ n := by
      have hmq : (m : ℚ) ≤ n := le_of_mul_le_mul_right (by linarith) he
      exact_mod_cast hmq
    simpa only [← hm, ← hn] using aux m n hm.ge hmn (hn.ge.trans hb)
  intro p
  induction p with
  | zero =>
    intro q _ _ hq
    apply le_sup_of_le_left
    apply hstart.trans
    apply C.antiZ
    intro j; simp only [face,Nat.cast_zero,zero_mul]; split <;> linarith
  | succ p ih =>
    intro q
    induction q with
    | zero => intro _ h; omega
    | succ q iq =>
      intro hpa hpq hq
      rcases hpq.eq_or_lt with eq|hlt
      · have eq' : p = q := by omega
        subst q; exact diag _ (by positivity) hpa
      have hp0 : 0 ≤ (p : ℚ) := by positivity
      have hlt' : (p+1 : ℚ) ≤ q := by exact_mod_cast (show p+1 ≤ q by omega)
      have hs := mul_le_mul_of_nonneg_right hlt' he.le
      simp only [Nat.cast_succ] at hpa hq ⊢
      have h1 := ih (q+1) (by linarith) (by omega) (by simpa only [Nat.cast_succ] using hq)
      have h2 := iq (by simpa only [Nat.cast_succ] using hpa) (by omega) (by linarith)
      rw [Nat.cast_succ] at h1 h2
      refine C.gridStep i (e := e) he (by nlinarith) (by linarith) hq ?_ ?_
      · rw [show ((p : ℚ)+1)*e - e = p*e by ring]; exact h1
      · rw [show ((q : ℚ)+1)*e - e = q*e by ring]; exact h2
end Cuts
end Interpolation

section Diagonal
variable {L I : Type*} [Lattice L] [IsModularLattice L] [BoundedOrder L]
  [DecidableEq I] [Fintype I] [Nonempty I]
namespace Cuts
variable (C : Cuts I L) (X : I → L)

def clip (d s : ℚ) : ℚ := max 0 (2*s - 1 - 2*d)

/-- The finite-function property used by the induction. Its derivation
from the arithmetic reading operation is separate. -/
def Transfer : Prop :=
  ∀ i j : I, ∀ d : ℚ, 0 < d → d < 1 →
    (∀ s : ℚ, 0 < s → s < 1 →
      X i ≤ C.V (face i (clip d s) s) (12*(1-s))) →
    ∀ t : ℚ, 0 < t → t < 1 →
      X j ≤ C.V (face i (clip d t) t) (12*(1-t))

lemma diagonal (start : ∀ i, X i ≤ C.Z (face i 0 1)) (recover : C.Transfer X)
    (g : I) (t : ℚ) (ht : 0 ≤ t) (ht' : t < 1) :
    X g ≤ C.V (level I t) (8*(1-t)) := by
  have base (i : I) {p : ℚ} : X i ≤ C.V (level I 0) p := by
    apply le_sup_of_le_left
    apply (start i).trans
    apply C.antiZ
    intro j; simp only [level,face]; split <;> linarith
  suffices go : ∀ n : ℕ, ∀ r : ℚ, 0 ≤ r → r < 1 →
      1 ≤ ((n : ℚ)+1)*(1-r) → ∀ j : I, X j ≤ C.V (level I r) (8*(1-r)) by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1-t))
    have hnt := (div_lt_iff₀ (by linarith : 0 < 1-t)).mp hn
    exact go n t ht ht' (by linarith) g
  intro n
  induction n with
  | zero =>
    intro r hr _ h j
    rw [Nat.cast_zero] at h
    rw [show r = 0 by linarith]
    exact base j
  | succ n ih =>
    intro r hr hr' hn j
    rcases hr.eq_or_lt with he|hrpos
    · rw [← he]; exact base j
    rw [Nat.cast_succ] at hn
    let d : ℚ := 1-r
    have hd : 0 < d := by unfold d; linarith
    have hd' : d < 1 := by unfold d; linarith
    have calc1 (s : ℚ) (hs : 0 < s) (hs' : s < 1) : clip d s ≤ s :=
      max_le hs.le (by linarith)
    have all (i : I) : X j ≤ C.V (face i (clip d r) r) (12*d) := by
      apply recover i j d hd hd' _ r hrpos hr'
      intro s hs hs'
      by_cases h : 2*s - 1 - 2*d ≤ 0
      · rw [clip,max_eq_left h]
        apply le_sup_of_le_left
        apply (start i).trans
        apply C.antiZ
        intro k; simp only [face]; split <;> linarith
      have hc : clip d s = 2*s-1-2*d := max_eq_right (by linarith)
      have hdg (u : ℚ) (hu : 0 ≤ u) (hu' : u ≤ clip d s) :
          X i ≤ C.V (level I u) (8*(1-u)) := by
        refine ih u hu (hu'.trans_lt ((calc1 s hs hs').trans_lt hs')) ?_ i
        have hcmp : 2*(1-r) ≤ 1-u := by unfold d at hc; linarith
        have tmp := mul_le_mul_of_nonneg_left hcmp (show (0:ℚ) ≤ n+1 by positivity)
        have tmp' := mul_nonneg (show 0 ≤ (n : ℚ) by positivity)
          (show (0:ℚ) ≤ 1-r by linarith)
        linarith
      exact (C.skew i (a := clip d s) (le_max_left _ _) (calc1 s hs hs') hs'.le (start i) hdg).trans
        (C.monoV le_rfl (by unfold depth; linarith))
    have cr : clip d r ≤ r := calc1 r hrpos hr'
    have hdif : r - clip d r ≤ 3*d := by
      have k := le_max_right (0:ℚ) (2*r - 1 - 2*d)
      unfold clip
      have eq : d = 1-r := rfl
      linarith
    apply C.pack (a := clip d r) (le_max_left _ _) cr hr'.le (by linarith) (by
      have e : d = 1-r := rfl; linarith)
    intro i
    exact (all i).trans (C.monoV le_rfl (by have e : d = 1-r := rfl; linarith))

lemma fullFace (start : ∀ i, X i ≤ C.Z (face i 0 1)) (recover : C.Transfer X)
    (g : I) (t : ℚ) (ht : 0 ≤ t) (ht' : t < 1) :
    X g ≤ C.V (face g t 1) (2*(1-t)) :=
  (C.skew g ht ht'.le le_rfl (start g)
    (fun a ha hat => C.diagonal X start recover g a ha (hat.trans_lt ht'))).trans
    (C.monoV le_rfl (by unfold depth; linarith))

end Cuts
end Diagonal

section FinalStep
namespace Cuts
variable {L I : Type*} [Lattice L] [IsModularLattice L] [BoundedOrder L]
  [DecidableEq I] [Fintype I] [Nonempty I]
variable (C : Cuts I L) (X : I → L)

/-- Local simultaneous increment. The last two premises are the splitting
rules with the new thickness on the chosen color. The common ambient
for the inequality may be the once-enlarged rectangle. -/
theorem synchronous (start : ∀ i, X i ≤ C.Z (face i 0 1)) (recover : C.Transfer X)
    (g : I) (δ : ℚ) (m : ℕ) (hd : 0 < δ) (hm : ((m : ℚ)+1)*δ = 1) (target : L)
    (last : C.Z (face g (1-δ) 1) ≤ target)
    (splitNew : ∀ t : ℚ, 0 ≤ t → t ≤ 1-δ →
      C.Z (face g t 1) ⊓ C.U (1-t) ≤ target) :
    X g ≤ target := by
  let Zt := fun k : ℕ => C.Z (face g (k*δ) 1)
  let Ut := fun k : ℕ => C.U (2*(1-k*δ))
  have bound (k : ℕ) (hk : k ≤ m) : (k : ℚ)*δ ≤ 1-δ := by
    have hq : (k : ℚ) ≤ m := by exact_mod_cast hk
    linarith [mul_le_mul_of_nonneg_right hq hd.le]
  apply telescope (X g) target Zt Ut m
  · simpa [Zt] using start g
  · simpa only [Zt, show (m : ℚ)*δ = 1-δ by linarith] using last
  · intro k hk
    exact C.fullFace X start recover g _ (by positivity)
      ((bound (k+1) hk).trans_lt (by linarith))
  · intro k _
    apply C.antiZ; intro i; simp only [face,Nat.cast_succ]
    split <;> linarith
  · intro k _
    apply C.antiU; rw [Nat.cast_succ]; linarith
  · intro k hk
    apply le_trans _ (splitNew _ (show 0 ≤ (k : ℚ)*δ by positivity) (bound k hk.le))
    apply inf_le_inf le_rfl
    apply C.antiU
    have h := bound (k+1) hk
    rw [Nat.cast_succ] at h ⊢
    linarith

end Cuts
end FinalStep

#print axioms commonCorrection
#print axioms mergeMany
#print axioms Cuts.pack
#print axioms Cuts.skew
#print axioms Cuts.diagonal
#print axioms telescope
#print axioms Cuts.synchronous
end Harbater
