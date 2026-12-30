module

public import Statement.Proof

/-!
# Proofs of the three submitted results

Statement.Proof identifies the maximal tame extension with the one in the
proof development, transfers the generator and relation minima, and proves
the bound for finite quotients over the rationals. Each declaration below
applies the corresponding proof at its full generality.
-/
public section

namespace TameSubmission

/-- Theorem A. Uniform topological generation over a fixed number field,
together with the lower bound along a sequence described in Statement.TheoremA. -/
theorem theorem_A (K : Type*) [Field K] [NumberField K] : Statement.TheoremA K :=
  Statement.theorem_A K

/-- Corollary 1.2. Harbater’s conjecture for finite continuous quotients
over the rationals with prescribed tame ramification. -/
theorem corollary : Statement.HarbaterConjecture :=
  Statement.corollary

/-- Theorem B. Finite profinite presentation and the two bounds on the
difference between the minimum numbers of relations and generators. -/
theorem theorem_B (k : Type) [Field k] [NumberField k] : Statement.TheoremB k :=
  Statement.theorem_B k

end TameSubmission
