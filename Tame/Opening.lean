module
public import Tame.Invitation
public import OAI.NumberTheory.ShaFiniteness.Slots
public import OAI.NumberTheory.ShaFiniteness.Ops.Theory

@[expose] public section

/-! The linear ordinary-fee functional, at exactly the requested scale.
No uniformity in a selected tuple is inserted into the approximation law. -/
open OAI.NumberTheory.ShaFiniteness
namespace Tame.Table
noncomputable section

def bill (D : Script) (C : ℝ) (q : ℚ) (b : Fee D → ℝ) :=
  b (.ordinary (actSlot q)) / (C * scale q)

theorem bill_fee (D : Script) {C : ℝ} (hC : 1 ≤ C) (q : ℚ) :
    IsFee (bill D C q) :=
  (IsFee.proj _).div_const (mul_nonneg (zero_le_one.trans hC) (scale_pos q).le)

theorem core (q : ℚ) : CoreStamp (actSlot q) := by
  exact ⟨rfl, (actSlot_ell q).trans (by norm_num)⟩

variable [TapeTheory] {D : Script}

theorem bill_eq (M : Model D) (C : ℝ) (q : ℚ) :
    bill D C q (M.budget targetMenu) = M.fee (.ordinary (actSlot q)) / (C * scale q) := by
  rw [bill,M.budget_valid (Fee.valid_ordinary (actSlot_mem q))]

theorem bill_bound (M : Model D) {C : ℝ} (hC : 1 ≤ C)
    (h : Opening C D M.fee) (q : ℚ) : bill D C q (M.budget targetMenu) ≤ 1 := by
  rw [bill_eq,div_le_one (mul_pos (zero_lt_one.trans_le hC) (scale_pos _))]
  exact h.ordinary (core q)

variable [OpsTheory] (t : Table) (sp : Spectator)

abbrev site (M : Model (t.script sp)) : Ops.Site t.weight (Fee (t.script sp)) :=
  M.site (t.eligible sp) targetMenu

theorem tensorize [Tensorization.{3}] (C : ℝ) (hC : 1 ≤ C)
    (init : ∃ M : Model (t.script sp), M.menu = ⊤ ∧ Opening C (t.script sp) M.fee) :
    ∃ M : Requested (t.script sp) targetMenu, ∃ T : TensorModel (t.site sp M.val),
      T.Approx (bill (t.script sp) C) := by
  obtain ⟨M,hm,ho⟩ := init
  refine Tensorization.tensorize
    (OpsTheory.space (D := t.script sp) (t.eligible sp) targetMenu_countable)
    _ (bill_fee _ hC) ?_
  exact ⟨⟨M,by rw [hm]; exact le_top⟩,bill_bound M hC ho⟩

theorem site_exists [Tensorization.{3}] [InitialTheory] :
    ∃ (C : ℝ) (sp : Spectator), 1 ≤ C ∧ ∀ t : Table,
      ∃ M : Requested (t.script sp) targetMenu, ∃ T : TensorModel (t.site sp M.val),
      T.Approx (bill (t.script sp) C) := by
  obtain ⟨C,sp,hC,h⟩ := initial
  exact ⟨C,sp,hC,fun t => t.tensorize sp C hC (h t)⟩

end
end Tame.Table
