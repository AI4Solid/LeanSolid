import Lean
import LeanSolid
-- Optional module imports are injected by the generator.

open Lean Elab Command
set_option maxHeartbeats 0
set_option pp.maxSteps 1000000
set_option pp.proofs false

run_cmd do
  let env ← getEnv
  let modOf := fun (n : Name) => (env.getModuleIdxFor? n).map fun i =>
    env.allImportedModuleNames[i.toNat]!
  let selected := fun (n : Name) => (modOf n).any fun m =>
    (`LeanSolid).isPrefixOf m || (`Adapters.PDEAtlas).isPrefixOf m
  let entries := env.constants.fold (init := #[]) fun a n c =>
    if selected n then a.push (n,c) else a
  for (n,c) in entries do
    let some r ← findDeclarationRangesCore? n | continue
    let kind ← match c with
      | .thmInfo _ => pure "theorem"
      | .defnInfo _ => pure "definition"
      | .opaqueInfo _ => pure "opaque"
      | .inductInfo _ => pure "inductive"
      | .axiomInfo _ => pure "axiom"
      | _ => continue
    let ax ← collectAxioms n
    let ty ← liftTermElabM do Meta.ppExpr c.type
    let doc ← findDocString? env n
    let refs := fun (e : Expr) => (e.getUsedConstants.filter selected).map Name.toString
    let obj := Json.mkObj [
      ("name",toJson n.toString), ("module",toJson ((modOf n).getD .anonymous).toString),
      ("kind",toJson kind), ("line",toJson r.selectionRange.pos.line),
      ("type",toJson ty.pretty), ("doc",toJson (doc.getD "")),
      ("axioms",toJson (ax.map Name.toString)), ("signature",toJson (refs c.type)),
      ("body",toJson ((c.value? true).map refs))]
    IO.println ("ENTRY " ++ obj.compress)
