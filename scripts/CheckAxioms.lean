import LocaleLean
import LocaleLean.Biframe
import LocaleLean.Congruence.ClearHeyting
import LocaleLean.Congruence.Lemma259
import LocaleLean.Congruence.Points
import LocaleLean.Congruence.Quotient
import LocaleLean.KSpace.Adjunction
import LocaleLean.KSpace
import LocaleLean.Reals.Affine
import LocaleLean.Reals.Inv
import LocaleLean.Reals.InvOps
import LocaleLean.Reals.Translate
import LocaleLean.SigmaFrame.Coherent
import LocaleLean.SigmaFrame.Presented
import Lean.Util.CollectAxioms

/-! Run `lake build` then `lake env lean scripts/CheckAxioms.lean`.
Inspect every project module, including helper definitions and theorems with names outside `LocaleLean`. -/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.filter (fun n => `LocaleLean |>.isPrefixOf n)
  for path in ← (System.FilePath.mk "LocaleLean").walkDir do
    if path.extension == some "lean" then
      let mod := (String.intercalate "." (path.withExtension "").components).toName
      unless modules.contains mod do throwError "Missing import for {mod} in axiom audit"
  let mut total : Nat := 0
  let mut thms : Nat := 0
  let mut seen : Array Name := #[]
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless `LocaleLean |>.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    total := total + 1
    if info.isTheorem then thms := thms + 1
    for ax in ← collectAxioms name do
      unless seen.contains ax do seen := seen.push ax
      unless permitted.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  if thms == 0 then throwError "No project theorems found"
  logInfo m!"Checked {total} declarations including {thms} theorems in {modules.size} modules"
  logInfo m!"Axioms {seen}"
