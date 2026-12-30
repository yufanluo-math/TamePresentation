module
public import Tame.FineMesh

@[expose] public section

/-! A symmetric coarse mesh and a common refinement work for a
prescribed finite family, even when the cutoffs are very large. -/
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology
namespace Tame
noncomputable section
variable {L : Type 1} [RankLat L] {w c : ℝ} (hw : 0 < w)

def symmetricMesh (hw : 0 < w) (n : ℕ) : Mesh where
  n := 2*n
  a := -(n*w)
  w := w
  pos := hw

theorem symmetric_top (n : ℕ) : (symmetricMesh hw n).top = n * w := by
  simp only [Mesh.top,Mesh.atLevel,symmetricMesh,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem trim_limit (x : F L) : Tendsto (fun n => (symmetricMesh hw n).trim x) atTop (𝓝 x) := by
  have h := (bt_tight x).tendsto_clip.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hw)
  simp only [Mesh.trim,symmetric_top]
  exact h

include hw in
theorem mesh_exists {ι : Type} [Finite ι] (x : ι → F L) (hc : 0 < c) :
    ∃ r : Refinement, r.g.w = w ∧ c * r.mesh.w ≤ 1/2000 ∧
      ∀ i, c * dist (x i) (r.g.trim (x i)) ≤ 1/2000 := by
  have h : ∀ᶠ n in atTop, ∀ i, c * dist (x i) ((symmetricMesh hw n).trim (x i)) ≤ 1/2000 := by
    apply eventually_all.mpr
    intro i
    have ht := ((tendsto_const_nhds (x := x i)).dist (trim_limit hw (x i))).const_mul c
    change Tendsto _ atTop (𝓝 (c * dist (x i) (x i))) at ht
    rw [dist_self,mul_zero] at ht
    exact ht.eventually_le_const (by norm_num)
  obtain ⟨n,hn⟩ := h.exists
  obtain ⟨k,hk⟩ := exists_nat_gt (2000*c*w)
  have hk' : 0 < (k:ℝ) := lt_trans (by positivity) hk
  refine ⟨⟨symmetricMesh hw n,k,by exact_mod_cast hk'⟩,rfl,?_,hn⟩
  change c * (w / k) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ hk']
  linarith only [hk]

end
end Tame
