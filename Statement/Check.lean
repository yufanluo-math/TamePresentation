module
import Statement.Proof
import Lean

#print propext
#print Classical.choice
#print Quot.sound
#print Statement.allowed
#print Statement.field
#print Statement.rationalPrimes
#print Statement.x
#print Statement.minimum
#print Statement.relations
#print Statement.TheoremA
#print Statement.HarbaterConjecture
#print Statement.TheoremB
#check @Statement.theorem_A
#check @Statement.corollary
#check @Statement.theorem_B
#print axioms Statement.theorem_A
#print axioms Statement.corollary
#print axioms Statement.theorem_B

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
      throwError "Axiom record differs from Lean Init at {n}"
    let some idx := env.getModuleIdxFor? n | throwError "No source of {n}"
    let src := env.header.moduleNames[idx.toNat]!
    unless (`Init).isPrefixOf src do throwError "Wrong axiom origin {src}"
    logInfo m!"IDENTICAL {n} from {src}"
  for n in #[`Statement.theorem_A, `Statement.corollary, `Statement.theorem_B] do
    let ax ← collectAxioms n
    unless ax.qsort Name.lt == expected.qsort Name.lt do throwError "Axioms of {n}: {ax}"
  for n in #[`Statement.Claim, `Statement.Proof] do
    let some i := env.header.moduleNames.findIdx? (· == n) | throwError "Missing {n}"
    let data := env.header.moduleData[i]!
    if n == `Statement.Claim then
      for h in data.imports do
        unless (`Mathlib).isPrefixOf h.module || h.module == `Init do
          throwError "Non-Mathlib import {h.module}"
    for c in data.constants do
      let ax ← collectAxioms c.name
      unless ax.all (expected.contains ·) do throwError "Axioms of {c.name}: {ax}"
    logInfo m!"{n}: {data.constants.size} exported records checked"
  logInfo m!"SUCCESS: three independent statements proved with exactly {expected}."
