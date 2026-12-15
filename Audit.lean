import UCVRP
import Lean.Util.CollectAxioms

open Lean

#check UC.Space.lemma2_routes
#check UC.Space.lemma3_max
#check UC.Space.lemma5_max
#check UC.proposition6_max
#check UC.Space.approximation
#check UC.Space.routeGuarantee
#print axioms UC.Space.lemma2
#print axioms UC.Space.lemma2_routes
#print axioms UC.Space.lemma3
#print axioms UC.Space.cover_iff
#print axioms UC.Space.lemma3_cover
#print axioms UC.Space.lemma3_max
#print axioms UC.Space.lemma5
#print axioms UC.Space.lemma5_routes
#print axioms UC.Space.lemma5_max
#print axioms UC.proposition6
#print axioms UC.proposition6_max
#print axioms UC.Space.proposition6_form
#print axioms UC.Space.localBound
#print axioms UC.Space.minimumBasis
#print axioms UC.Space.maximumMatching
#print axioms UC.Space.runExists
#print axioms UC.Space.runBound
#print axioms UC.Space.theorem1
#print axioms UC.Space.routeGuarantee
#print axioms UC.Space.candidates_exist
#print axioms UC.Space.approximation

-- Check all imported project constants, including private auxiliaries.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if (`UCVRP).isPrefixOf env.header.moduleNames[idx.toNat]! then
        roots := roots.push n
  if roots.isEmpty then throwError "No UCVRP declarations found."
  let (_, st) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  for n in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
  logInfo m!"Checked {roots.size} project declarations. Transitive axioms: {st.axioms}"
