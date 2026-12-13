import Lean
import LeanSolid
open Lean Elab Command
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let ds := env.constants.fold (init := #[]) fun a n v =>
    match env.getModuleIdxFor? n with
    | some i => if (`LeanSolid).isPrefixOf env.allImportedModuleNames[i.toNat]! then a.push (n,v) else a
    | none => a
  for (name, info) in ds do
    let some i := env.getModuleIdxFor? name | continue
    let m := env.allImportedModuleNames[i.toNat]!
    unless (`LeanSolid).isPrefixOf m do continue
    let .thmInfo _ := info | continue
    let some r ← findDeclarationRangesCore? name | continue
    let ty ← liftTermElabM do Meta.ppExpr info.type
    IO.println s!"ROW\t{m}\t{r.selectionRange.pos.line}\t{name}\t{(toString ty).replace "\n" " "}"

