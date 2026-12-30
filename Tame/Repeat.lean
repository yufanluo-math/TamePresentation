module
public import Tame.Distribution
public import OAI.NumberTheory.ShaFiniteness.Flags.Reading

@[expose] public section

/-! Tensoring two arbitrary uniform finite readings with the same
correlation. The metric identity uses the actual tensor law of the meter. -/

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

namespace Tame.Rounding
noncomputable section
variable {Ω A B X : Type*} [Flags X] (m : Meter X)
  {r : TapeBits → Ω} {x : Ω → A} {y : Ω → B}

theorem same_distance (hr : Balanced r)
    (hx : Balanced (fun w => x (r w))) (hy : Balanced (fun w => y (r w)))
    {s : TapeBits → Ω} (hs : Balanced s) :
    dist (m.read (fun w => x (s w))) (m.read (fun w => y (s w))) =
      dist (m.read (fun w => x (r w))) (m.read (fun w => y (r w))) := by
  obtain ⟨g,hg⟩ := hr.exists_gate hs
  simp_rw [← hg]
  rw [m.read_gate hx, m.read_gate hy]
  exact dist_gateAct ..

def cons (A : Type*) (n : ℕ) : A × (Fin n → A) ≃ (Fin (n+1) → A) :=
  Fin.consEquiv (fun _ => A)

theorem copies_cons (x : Ω → A) (n : ℕ) (z : Ω × (Fin n → Ω)) :
    copies x (n+1) (cons Ω n z) = cons A n (x z.1,copies x n z.2) := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => simp [copies, cons, Fin.consEquiv]

theorem copy_distance (ht : m.Tensor) (r : Reg Ω)
    (hx : Balanced (fun w => x (r w))) (hy : Balanced (fun w => y (r w)))
    (n : ℕ) :
    ∃ q : Reg (Fin n → Ω), Balanced (fun w => copies x n (q w)) ∧
      Balanced (fun w => copies y n (q w)) ∧
      dist (m.read (fun w => copies x n (q w))) (m.read (fun w => copies y n (q w))) ^ 2 =
      n * dist (m.read (fun w => x (r w))) (m.read (fun w => y (r w))) ^ 2 := by
  induction n with
  | zero =>
    obtain ⟨q,_⟩ := Reg.exists_bits (α := Fin 0 → Ω) ∅ (by simp)
    refine ⟨q, balanced_subsingleton _, balanced_subsingleton _, ?_⟩
    rw [m.read_subsingleton, m.read_subsingleton, dist_self]
    simp
  | succ n ih =>
    obtain ⟨q,hq,hq',he⟩ := ih
    obtain ⟨s,hd⟩ := Reg.exists_disjoint r.card_eq q.bits
    have hs : Balanced (fun w => x (s w)) := s.balanced.map_of_balanced x r.balanced hx
    have hs' : Balanced (fun w => y (s w)) := s.balanced.map_of_balanced y r.balanced hy
    have d := Finset.disjoint_coe.mpr hd
    have h1 := s.dep.map x
    have h2 := s.dep.map y
    have h3 := q.dep.map (copies x n)
    have h4 := q.dep.map (copies y n)
    have hb := hs.prod hq h1 h3 d
    have hb' := hs'.prod hq' h2 h4 d
    refine ⟨(s.prod q hd).relabel (cons Ω n), ?_, ?_, ?_⟩
    · simp only [Reg.relabel_apply,Reg.prod_apply,copies_cons]
      exact hb.equiv (cons A n)
    · simp only [Reg.relabel_apply,Reg.prod_apply,copies_cons]
      exact hb'.equiv (cons B n)
    simp only [Reg.relabel_apply, Reg.prod_apply, copies_cons]
    rw [m.read_equiv hb, m.read_equiv hb', m.read_prod hb, m.read_prod hb',
      ht.dist_sq d (m.ch_read hs h1) (m.ch_read hs' h2) (m.ch_read hq h3) (m.ch_read hq' h4),
      he, same_distance m r.balanced hx hy s.balanced, Nat.cast_succ, add_mul, one_mul, add_comm]

end
end Tame.Rounding
