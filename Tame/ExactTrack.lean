module
public import OAI.NumberTheory.ShaFiniteness.Chi.Walk
public import OAI.NumberTheory.ShaFiniteness.Chi.Cover

@[expose] public section

/-! At a grid vertex no mesh error is incurred. This strengthens the
weighted-track estimate of OpenAI Math, ShaFiniteness/Chi/Track
(Apache-2.0), at those points. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
namespace Tame.Aux
open Stage Tower Chi
noncomputable section
variable {H : Stage} {M : H.Motion} {T : Tower M}
  {F : T.Flow} {g : Levels} {N : Fin (g.n+1) → T.Lat} {U : Fin g.n → T.Sub}

theorem exact_weight (h : Track F g N U) (hg : g.hi = 0) (k : Fin (g.n+1))
    {A : T.Sub} (ha : F.Stable A)
    (stay : ∀ i : Fin g.n, i.succ ≤ k → A ≤ U i)
    (pay : ∀ i : Fin g.n, k < i.succ → U i ≤ A) :
    Weighted (N (Fin.last _)) A (F.shift (-(g k)) (N 0)) := by
  have aux (j) : Weighted (N j) A (F.shift (g j - g (min j k)) (N 0)) := by
    induction j using Fin.induction with
    | zero =>
      rw [min_eq_left (Fin.zero_le _),sub_self]
      simpa using weighted_self (N 0) A
    | succ i ih =>
      rw [h.step i]
      rcases le_or_gt i.succ k with ht|ht
      · rw [min_eq_left ht,sub_self]
        rw [min_eq_left ((show i.castSucc < i.succ from Fin.castSucc_lt_succ).le.trans ht),sub_self] at ih
        exact ih.stay (stay i ht) (h.steady _) (g.jump_pos _).le
      · have hki : k ≤ i.castSucc := Nat.le_of_lt_succ (show k.val < i.val + 1 from ht)
        rw [min_eq_right ht.le,show g i.succ - g k =
          g.jump i + (g i.castSucc - g k) by unfold Levels.jump; ring,F.shift_add]
        rw [min_eq_right hki] at ih
        exact ih.pay ha (pay i ht) _
  have e := aux (Fin.last _)
  rw [min_eq_right (Fin.le_last _),← show g.hi = g (Fin.last _) from rfl,hg,zero_sub] at e
  exact e

variable {E : ℕ → T.Sub}

theorem weighted_at (h : Track F g N (fun i => E (i.val+1))) (hg : g.hi = 0)
    (hem : Antitone E) (hs : ∀ i, F.Stable (E i)) (k : Fin (g.n+1)) (i : ℕ)
    (hl : k.val ≤ i) (hr : i ≤ k.val+1) :
    Weighted (N (Fin.last _)) (E i) (F.shift (-(g k)) (N 0)) :=
  exact_weight h hg k (hs i) (fun j hj => hem ((show j.val+1 ≤ k.val from hj).trans hl))
    (fun j hj => hem (hr.trans (show k.val + 1 ≤ j.val + 1 from hj)))

end
end Tame.Aux
