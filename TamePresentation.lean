module

public import TameSolution
public import ExtraReplay.Paper
import Lean

/-!
# Tame Galois groups with restricted ramification

Import this module to use the results. The build checks the declarations
selected for Comparator as well as the original article statements.
-/

#print axioms TameSubmission.theorem_A
#print axioms TameSubmission.corollary
#print axioms TameSubmission.theorem_B

open Lean in
run_cmd do
  let expected : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[`TameSubmission.theorem_A, `TameSubmission.corollary,
             `TameSubmission.theorem_B] do
    let ax ← collectAxioms n
    unless ax.qsort Name.lt == expected.qsort Name.lt do
      throwError "Unexpected axiom set for {n}: {ax}"
  logInfo "All three submitted results use exactly the three standard axioms."
