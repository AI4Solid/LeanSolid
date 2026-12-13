import Lean
import LeanSolid
open Lean Elab Command Meta

set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let ds := env.constants.fold (init := #[]) fun a n v =>
    match env.getModuleIdxFor? n with
    | some i => if (`LeanSolid).isPrefixOf env.allImportedModuleNames[i.toNat]! then a.push (n,v) else a
    | none => a
  let mut count := 0
  for (name, info) in ds do
    let .thmInfo _ := info | continue
    if (← findDeclarationRangesCore? name).isNone then continue
    count := count + 1
    liftTermElabM do
      forallTelescope info.type fun xs target => do
        for x in xs do
          let ty ← inferType x
          if ← isProp ty then
            if ← withReducible (isDefEq ty target) then
              IO.println s!"REPEAT {name} {← ppExpr ty}"
        if let some (_, l, r) := target.eq? then
          if l == r then IO.println s!"REFLEXIVE {name}"
  IO.println s!"SCREENED {count}"
