import LocaleLean.Constructive.Compare
import LocaleLean.Constructive.Prices
import LocaleLean.Constructive.QuotientJoins
import LocaleLean.Constructive.ListedZeroOne
import LocaleLean.Constructive.LineModel
import LocaleLean.Constructive.Fan
import LocaleLean.Constructive.Cantor
import LocaleLean.Constructive.ListedLaws
import LocaleLean.Constructive.GluePrice
import LocaleLean.Constructive.Recurrence
import Lean.Util.CollectAxioms

/-! Run `lake build` then `lake env lean scripts/CheckConstructive.lean`.
Every declaration in `LocaleLean/Constructive`, except the comparisons with the classical
definitions and with Cantor space and the model on the real line, must be free of
`Classical.choice`. So must the results listed below, which other files share. `propext` and
`Quot.sound` are allowed. -/

open Lean

run_cmd do
  let env ← getEnv
  let classical := #[`LocaleLean.Constructive.Compare, `LocaleLean.Constructive.Cantor,
    `LocaleLean.Constructive.LineModel]
  let shared := #[``SigmaSublocale.sup_sInf, ``SigmaSublocale.pullback_sup,
    ``SigmaSublocale.pullback_sInf, ``SigmaSublocale.pullback_openSub,
    ``SigmaSublocale.pullback_closedSub, ``SigmaSublocale.pullback_comp,
    ``SigmaSublocale.core_stable, ``SigmaSublocale.isFitted_of_closedSub_eq_sInf,
    ``densestSub, ``le_densestSub]
  for path in ← (System.FilePath.mk "LocaleLean/Constructive").walkDir do
    if path.extension == some "lean" then
      let mod := (String.intercalate "." (path.withExtension "").components).toName
      unless env.header.moduleNames.contains mod do
        throwError "Missing import for {mod} in constructive audit"
  let mut names := shared
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if (`LocaleLean.Constructive).isPrefixOf mod && !classical.contains mod then
      names := names.push name
  for name in names do
    for ax in ← collectAxioms name do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "{name} depends on {ax}"
  logInfo m!"Checked {names.size} declarations: only propext and Quot.sound"
