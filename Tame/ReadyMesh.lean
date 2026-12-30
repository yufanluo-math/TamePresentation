module
public import Tame.SelectMesh
public import Tame.MeshLimits

@[expose] public section

/-! An actual refinement, chosen before any observation leaf.
The reference flag is included among the finitely many cutoffs. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real
namespace Tame.Table.Packet
noncomputable section
variable {t : Table} {ξ α P ε : ℝ} {s : Packet t ξ} {N l : ℕ}
  {V B : Type} [Fintype V] {w : V → ℝ} (u : Ops.Site w B)
  (z : Reg (s.U N l))

def Ready (r : Refinement) (α P ε : ℝ) : Prop :=
  let c := α * scaleOf l
  let x := Q u z 1
  c * r.g.w = 5 * (P + log t.p.val) ∧
  c * r.mesh.w ≤ 1/2000 ∧
  (∀ v, c * dist (Q u z v) (r.g.trim (Q u z v)) ≤ 1/2000) ∧
  scaleOf l * (2*√(2*s.beta N l) + 2*r.g.w + 2*dist x (r.g.trim x)) ≤ ε ^ 2

theorem ready_exists (ha : 0 < α) (hP : 0 < P) (hl : 0 < l)
    (hb : scaleOf l * (2*√(2*s.beta N l)) ≤ ε ^ 2 / 2)
    (he : 10 * (P + log t.p.val) + 1 ≤ α * ε^2 / 2) :
    ∃ r : Refinement, Ready u z r α P ε := by
  let c := α * scaleOf l
  have hc := mul_pos ha (scale_positive hl)
  let d := 5 * (P + log t.p.val)
  have hd : 0 < d := mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hP
    (log_nonneg (by exact_mod_cast t.p.property.pos)))
  obtain ⟨r,hw,hf,ht⟩ := mesh_exists (div_pos hd hc) (Q u z) hc
  have h : α * scaleOf l * r.g.w = 5 * (P + log t.p.val) := by
    rw [hw,mul_div_cancel₀ _ hc.ne']
  refine ⟨r,h,hf,ht,?_⟩
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_left hb ha.le,he,h,ht 1]

end
end Tame.Table.Packet
