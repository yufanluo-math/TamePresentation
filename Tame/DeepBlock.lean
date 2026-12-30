module
public import Tame.Chart
public import Tame.GridSpacing

@[expose] public section

/-! Depth is fixed before averaging. A single long window suffices for
every embedding and every grid point. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits Filter
namespace Tame.Aux.Chart
open Tower
noncomputable section
variable [TapeTheory] [FlagTheory.{1}] {D : Script} {S : FS D} {p : Nat.Primes}
  {R : S.Dose p} {j : S.menu} (C : Chart R j) (w : FinEmb D.K p)
  {P d : ℝ}

def Long (R : S.Dose p) (j : S.menu) (P d : ℝ) : Prop :=
  P ≤ d ∧ ∀ w : FinEmb D.K p, (L w j).down d ≤ (K w R j).down P

theorem exists_long (R : S.Dose p) (j : S.menu) (P : ℝ) : ∃ d, Long R j P d := by
  have h : ∀ᶠ d in atTop, ∀ w : FinEmb D.K p, (L w j).down d ≤ (K w R j).down P :=
    eventually_all.mpr (fun w => (L w j).ev_down_le _)
  exact ((eventually_ge_atTop P).and h).exists

def Wide (P : ℝ) : Prop := ∀ z, C.c * C.r.g.w ≤ z → P ≤ j.val.lo p z

theorem active_wide {ρ : ℚ} (hρ : j.val = actSlot ρ) (hp : 0 ≤ P)
    (h : scale ρ * (5 * (P + Real.log p.val)) ≤ C.c * C.r.g.w) : C.Wide P := by
  intro z hz
  rw [hρ]
  exact power_depth ρ p hp (h.trans hz)

abbrev time (i : Fin ((C.r.grid C.pos).n+1)) := -(C.r.grid C.pos i)

theorem time_nn (i : Fin ((C.r.grid C.pos).n+1)) : 0 ≤ C.time i :=
  neg_nonneg.mpr (((C.r.grid C.pos).le_hi i).trans_eq (C.r.grid_hi C.pos))

theorem into_long (h : Long R j P d) (i : Fin ((C.r.grid C.pos).n+1)) :
    (((S.slot j).flow (v w)).act (C.time i)).Sends ((L w j).down d) ((K w R j).down P) := by
  apply ((S.slot j).flow (v w)).shift_le.mp
  rw [Tower.Flow.shift_down]
  exact (Lat.down_mono d ((S.slot j).shift_pos (v w) (C.time_nn i))).trans (h.2 w)

theorem deep (h : C.Wide P) (k : ℕ) (i : Fin ((C.r.grid C.pos).n+1))
    (hi : i.val < C.r.index (k+1)) {z} (hz : z ∈ L w j) (ht : z ∈ C.red w (C.W (k+2))) :
    ((S.slot j).flow (v w)).act (C.time i) z ∈ (K w R j).down P := by
  let F := (S.slot j).flow (v w)
  by_cases he : k+2 ≤ C.r.g.n
  · let q : Fin ((C.r.grid C.pos).n+1) := ⟨C.r.index (k+2),by
      rw [Refinement.index,ite_eq_left he]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ he)⟩
    have eq : C.E q.val = C.W (k+2) := C.r.align _ _
    have hw := (C.weight w q q.val le_rfl (Nat.le_succ _)).down P
    rw [eq] at hw
    apply hw.lower (C.stable w (C.w_cheap _) _ ht)
    have hh := h _ (C.r.spacing C.pos he i q hi rfl)
    have hs : F.shift (C.r.grid C.pos q - C.r.grid C.pos i) (L w j) ≤ (L w j).down P :=
      ((S.slot j).shift_lo (v w) _).trans ((L w j).down_anti hh)
    change F.act (C.time i) z ∈ (F.shift (C.time q) (L w j)).down P
    rw [← F.shift_down,F.mem_shift,← Tower.Hom.mul_apply,← F.add]
    rw [time,time,neg_neg,← sub_eq_add_neg]
    exact F.shift_le.mp hs hz
  · have hb : C.W (k+2) = ⊥ := (C.r.g.bands C.x).beyond (lt_of_not_ge he)
    rw [hb,red,(routed_embed S j _).toGrade.bot,(S.slot j).red_bot,Sub.mem_bot] at ht
    rw [ht,map_zero]
    exact Lat.zero_mem _

end
end Tame.Aux.Chart
