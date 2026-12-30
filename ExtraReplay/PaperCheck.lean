module
import ExtraReplay.Paper
import Lean

#print Paper.Support
#print Paper.infinity
#print Paper.full
#print Paper.supportQ
#check @Paper.full_eq
#check @Paper.supportQ_finite
#check @Paper.theorem_A
#check @Paper.corollary
#check @Paper.theorem_B
#check @Paper.balanced
#check @Paper.unramified
#print axioms Paper.theorem_A
#print axioms Paper.corollary
#print axioms Paper.theorem_B
#print axioms Paper.balanced
#print axioms Paper.unramified

open Lean in
run_cmd do
  let env ← getEnv
  let expected : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let init ← importModules #[{module := `Init}] {} (trustLevel := 0) (loadExts := false)
    (level := .private)
  for n in expected do
    let some std := init.toKernelEnv.find? n | throwError "Missing standard axiom {n}"
    let some used := env.toKernelEnv.find? n | throwError "Unresolved axiom {n}"
    unless (std matches .axiomInfo _) && std == used do
      throwError "Nonstandard axiom {n}"
    logInfo m!"IDENTICAL {n} in Init"
  let some i := env.header.moduleNames.findIdx? (· == `ExtraReplay.Paper)
    | throwError "Missing statement module"
  let md := env.header.moduleData[i]!
  for c in md.constants do
    let ax ← collectAxioms c.name
    unless ax.all (expected.contains ·) do throwError "Axioms of {c.name}: {ax}"
  for n in #[`Paper.theorem_A, `Paper.corollary, `Paper.theorem_B,
             `Paper.balanced, `Paper.unramified] do
    let ax ← collectAxioms n
    unless ax.qsort Name.lt == expected.qsort Name.lt do throwError "Axioms of {n}: {ax}"
  logInfo m!"SUCCESS: {md.constants.size} exports checked. All five results use exactly {expected}."
