module
public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1Restriction

@[expose] public noncomputable section
namespace Harbater.Relations
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Function
open OAI.NumberTheory.BirchSwinnertonDyer BSD BSD.Common BSD.Common.CRep
open _root_.CategoryTheory CategoryTheory
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 1800000
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : CRep R G}

/- The following low-degree identities are adapted from OpenAI,
OAI/NumberTheory/BirchSwinnertonDyer/BSD/Common/Ratio.lean, lines 22-108,
revision 0364b3e06d1c3b91010358658966a9ae79491f15. They are included
directly to avoid importing the subsequent Brauer group machinery. -/
private lemma d_two (f : M.Cochain 2) (x) :
    M.d 2 f x = M.ρ (x 0) (f ![x 1,x 2]) - f ![x 0*x 1,x 2] +
      f ![x 0,x 1*x 2] - f ![x 0,x 1] := by
  rw [d_apply, Simplex.δ, Fin.sum_univ_four]
  let y := walk 1 x
  have a := congrFun (steps_walk 1 x) 0
  have b := congrFun (steps_walk 1 x) 1
  have c := congrFun (steps_walk 1 x) 2
  change y 0 * (y 1)⁻¹ = _ at a
  change y 1 * (y 2)⁻¹ = _ at b
  change y 2 * (y 3)⁻¹ = _ at c
  have h₀ : steps (y ∘ (0 : Fin 4).succAbove) = ![x 1,x 2] := by
    ext i; fin_cases i
    · exact b
    · exact c
  have h₁ : steps (y ∘ (1 : Fin 4).succAbove) = ![x 0*x 1,x 2] := by
    ext i; fin_cases i
    · change y 0 * (y 2)⁻¹ = x 0 * x 1
      rw [← a,← b,mul_assoc,inv_mul_cancel_left]
    · exact c
  have h₂ : steps (y ∘ (2 : Fin 4).succAbove) = ![x 0,x 1*x 2] := by
    ext i; fin_cases i
    · exact a
    · change y 1 * (y 3)⁻¹ = x 1 * x 2
      rw [← b,← c,mul_assoc,inv_mul_cancel_left]
  have h₃ : steps (y ∘ (3 : Fin 4).succAbove) = ![x 0,x 1] := by
    ext i; fin_cases i
    · exact a
    · exact b
  rw [h₀,h₁,h₂,h₃]
  have e : (walk 1 x 1)⁻¹ = x 0 := by simpa [y] using a
  simp [e, sub_eq_add_neg]

/-- Evaluation of a 1-cochain. -/
def ev1 (f : M.cochains.X 1) (g : G) : M := f (fun _ => g)

/-- Evaluation of a 2-cochain. -/
def ev2 (f : M.cochains.X 2) (g h : G) : M := f ![g,h]

lemma ext1 {f f' : M.cochains.X 1} (h : ∀ g, ev1 f g = ev1 f' g) : f = f' := by
  refine ContinuousMap.ext fun x => ?_
  rw [show x = fun _ => x 0 by ext i; fin_cases i; rfl]
  exact h _

lemma ext2 {f f' : M.cochains.X 2} (h : ∀ g k, ev2 f g k = ev2 f' g k) : f = f' := by
  refine ContinuousMap.ext fun x => ?_
  rw [show x = ![x 0,x 1] by ext i; fin_cases i <;> rfl]
  exact h _ _

lemma ev2_d (f : M.cochains.X 1) (g h) :
    ev2 (M.cochains.d 1 2 f) g h = M.ρ g (ev1 f h) - ev1 f (g*h) + ev1 f g := by
  rw [show M.cochains.d 1 2 = _ from M.cochains_d 1]
  exact d_one f ![g,h]

lemma cycle2_iff (f : M.cochains.X 2) :
    M.cochains.d 2 (2+1) f = 0 ↔
    ∀ g h k, M.ρ g (ev2 f h k) - ev2 f (g*h) k + ev2 f g (h*k) - ev2 f g h = 0 := by
  rw [show M.cochains.d 2 (2+1) = _ from M.cochains_d 2]
  constructor
  · intro e g h k
    exact (d_two f ![g,h,k]).symm.trans
      (congrArg (fun z : M.Cochain (2+1) => z ![g,h,k]) e)
  · intro e
    exact ContinuousMap.ext fun x => (d_two f x).trans (e ..)

/-- Construct a 1-cochain from a locally constant function. -/
def chain1 (f : G → M) (hf : IsLocallyConstant f) : M.cochains.X 1 :=
  (⟨_,hf.continuous.comp (continuous_apply (0 : Fin 1))⟩ : M.Cochain 1)

lemma ev1_chain1 (f : G → M) (hf) (g) : ev1 (chain1 f hf) g = f g := rfl

def chain2 (f : G → G → M) (hf : IsLocallyConstant (Function.uncurry f)) : M.cochains.X 2 :=
  (⟨_,hf.continuous.comp ((continuous_apply (0 : Fin 2)).prodMk
    (continuous_apply 1))⟩ : M.Cochain 2)

lemma ev2_chain2 (f : G → G → M) (hf) (g h) : ev2 (chain2 f hf) g h = f g h := rfl

lemma lc_ev1 [DiscreteTopology M] (f : M.cochains.X 1) : IsLocallyConstant (ev1 f) :=
  (IsLocallyConstant.iff_continuous _).mpr
    (ContinuousMap.continuous f |>.comp (continuous_pi fun _ => continuous_id))

lemma lc_ev2 [DiscreteTopology M] (f : M.cochains.X 2) :
    IsLocallyConstant (Function.uncurry (ev2 f)) :=
  (IsLocallyConstant.iff_continuous _).mpr
    (ContinuousMap.continuous f |>.comp (show Continuous (fun s : G × G => ![s.1,s.2]) from
      continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd))


#print axioms cycle2_iff

end Harbater.Relations
