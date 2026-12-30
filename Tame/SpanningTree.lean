module
public import Tame.Induced
public import Tame.Gaschutz

@[expose] public section

/-! A spanning tree of the Schreier graph, with representatives normalised along its edges. -/
namespace Tame.Lifting
open Function Subgroup
universe u
variable {G : Type u} [Group G] {m : ℕ}

open MulAction
variable {Ω : Type u} [MulAction G Ω]

def keeps (D : Finset Ω) : Subgroup G where
  carrier := {g | ∀ i, g • i ∈ D ↔ i ∈ D}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    intro i
    rw [mul_smul,hx,hy]
  inv_mem' {x} hx := by
    intro i
    simpa using (hx (x⁻¹ • i)).symm

lemma keeps_of_maps {D : Finset Ω} {g : G} (h : ∀ i ∈ D, g • i ∈ D) : g ∈ keeps D := by
  let f : D → D := fun i => ⟨g • i.val,h i.val i.property⟩
  have inj : Injective f := by
    intro i j e
    exact Subtype.ext ((MulAction.injective g) (congrArg Subtype.val e))
  intro i
  refine ⟨fun hi => ?_,h i⟩
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj ⟨g • i,hi⟩
  exact (show j.val = i from MulAction.injective g (congrArg Subtype.val hj)) ▸ j.property

abbrev Arcs (m : ℕ) (Ω : Type u) := Fin m × Ω

variable (x : Fin m → G) (o : Ω)

def Reached (D : Finset Ω) : Prop :=
  ∃ (r : Ω → G) (B : Finset (Arcs m Ω)), o ∈ D ∧ r o = 1 ∧
    (∀ i ∈ D, r i • o = i) ∧ B.card < D.card ∧
    (∀ e ∈ B, e.2 ∈ D ∧ (x e.1)⁻¹ • e.2 ∈ D ∧
      x e.1 * r ((x e.1)⁻¹ • e.2) = r e.2) ∧
    ∀ P : Ω → Prop, P o →
      (∀ e ∈ B, P ((x e.1)⁻¹ • e.2) → P e.2) → ∀ i ∈ D, P i

lemma singleton_reached : Reached x o {o} := by
  exact ⟨fun _ => 1,∅,by simp, rfl, by simp, by simp, by simp,
    fun P h _ => by simpa using h⟩

lemma grow [DecidableEq Ω] {D : Finset Ω} (hd : Reached x o D)
    (j) (i) (hi : i ∈ D) (hf : x j • i ∉ D) :
    Reached x o (insert (x j • i) D) := by
  classical
  obtain ⟨r,B,ho,hr,hm,hb,he,hc⟩ := hd
  let q := x j • i
  let e : Arcs m Ω := (j,q)
  let w (a : Ω) := if a = q then x j * r i else r a
  have old (a) (ha : a ∈ D) : w a = r a :=
    ite_eq_right (show a ≠ q from fun h => hf (show q ∈ D from h ▸ ha))
  have new : w q = x j * r i := ite_eq_left rfl
  refine ⟨w,insert e B,Finset.mem_insert_of_mem ho,(old o ho).trans hr,?_,?_,?_,?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · change w q • o = q
      rw [new,mul_smul,hm i hi]
    · rw [old a ha,hm a ha]
  · rw [Finset.card_insert_of_notMem hf]
    exact lt_of_le_of_lt (Finset.card_insert_le _ _) (Nat.succ_lt_succ hb)
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · change q ∈ insert q D ∧ (x j)⁻¹ • (x j • i) ∈ insert q D ∧
        x j * w ((x j)⁻¹ • (x j • i)) = w q
      rw [inv_smul_smul,old i hi,new]
      exact ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hi,rfl⟩
    · obtain ⟨h₁,h₂,h₃⟩ := he a ha
      exact ⟨Finset.mem_insert_of_mem h₁,Finset.mem_insert_of_mem h₂,
        by rw [old _ h₂,old _ h₁,h₃]⟩
  · intro P hp hn a ha
    have prev := hc P hp (fun l hl => hn l (Finset.mem_insert_of_mem hl))
    rcases Finset.mem_insert.mp ha with rfl|ha
    · apply hn e (Finset.mem_insert_self _ _)
      change P ((x j)⁻¹ • (x j • i))
      rw [inv_smul_smul]; exact prev i hi
    · exact prev a ha

structure Tree (x : Fin m → G) (t : Transversal G Ω) where
  B : Finset (Arcs m Ω)
  small : B.card < Nat.card Ω
  flat (e) : e ∈ B → t.loop (x e.1) e.2 = 1
  connected : ∀ P : Ω → Prop, P t.pt →
    (∀ e ∈ B, P ((x e.1)⁻¹ • e.2) → P e.2) → ∀ i, P i

theorem exists_tree [Finite Ω] [IsPretransitive G Ω] (N : Subgroup G)
    (hx : span x ⊔ N = ⊤) (hn : ∀ n : N, ∀ i : Ω, (n:G) • i = i) :
    ∃ t : Transversal G Ω, t.pt = o ∧ Nonempty (Tree x t) := by
  classical
  let _ := Fintype.ofFinite Ω
  let A := {D : Finset Ω | Reached x o D}
  obtain ⟨D,hd,hmax⟩ := (Set.toFinite A).exists_maximal ⟨{o},singleton_reached x o⟩
  have closed (j) (i) (hi : i ∈ D) : x j • i ∈ D := by
    by_contra h
    exact h (hmax (show insert (x j • i) D ∈ A from grow x o hd j i hi h)
      (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  have all : (⊤ : Subgroup G) ≤ keeps D := by
    rw [← hx]
    refine sup_le ((span_le _).mpr fun j => keeps_of_maps (closed j)) ?_
    intro g hg i
    rw [hn ⟨g,hg⟩ i]
  obtain ⟨r,B,ho,hr,hm,hb,he,hc⟩ := hd
  have allD (i) : i ∈ D := by
    obtain ⟨g,rfl⟩ := exists_smul_eq G o i
    exact (all (mem_top g) o).mpr ho
  let t : Transversal G Ω := ⟨o,r,hr,fun i => hm i (allD i)⟩
  refine ⟨t,rfl,⟨B,?_,?_,fun P hp hs i => hc P hp hs i (allD i)⟩⟩
  · rw [Nat.card_eq_fintype_card]
    exact hb.trans_le (Finset.card_le_univ D)
  · intro e h
    apply Subtype.ext
    change (r e.2)⁻¹ * x e.1 * r ((x e.1)⁻¹ • e.2) = 1
    rw [mul_assoc,(he e h).2.2,inv_mul_cancel]

end Tame.Lifting
