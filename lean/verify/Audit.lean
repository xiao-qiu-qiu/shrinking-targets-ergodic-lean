import ShrinkingTargets

open Lean

set_option pp.proofs false
set_option pp.funBinderTypes true
set_option pp.fullNames true

#check ST.universal_ergodic
#check ST.bernoulli_counterexample
#check ST.fourier_counting
#print axioms ST.universal_ergodic
#print axioms ST.bernoulli_counterexample
#print axioms ST.fourier_counting

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : NameSet := {}
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod.toString.startsWith "ST" || mod == `ShrinkingTargets do continue
    modules := modules + 1
    for info in data.constants do
      if let .axiomInfo _ := info then throwError "Unexpected postulate {info.name}"
      let axioms ← collectAxioms info.name
      for ax in axioms do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
        found := found.insert ax
      logInfo m!"Declaration {mod} {info.name} {axioms}"
      decls := decls + 1
      if info.isTheorem then proofs := proofs + 1
    logInfo m!"Audited {mod} ({data.constants.size} declarations)"
  for ax in allowed do
    unless found.contains ax do throwError "Missing standard axiom {ax}"
  logInfo m!"{modules} modules, {decls} declarations, {proofs} theorems"
  logInfo m!"Axiom union {found.toList}"
  for name in #[``ST.universal_ergodic, ``ST.bernoulli_counterexample, ``ST.fourier_counting] do
    let some (.thmInfo info) := env.find? name | throwError "Missing theorem {name}"
    let used := info.type.getUsedConstants
    for c in used do
      let some idx := env.getModuleIdxFor? c | throwError "Unknown constant {c}"
      let mod := env.header.moduleNames[idx.toNat]!
      unless #[`Init, `Lean, `Std, `Mathlib, `Batteries].any (·.isPrefixOf mod) do
        throwError "{name} mentions {c} from {mod} in its statement"
    logInfo m!"Native type {name} ({used.size} constants): {used.toList}"
