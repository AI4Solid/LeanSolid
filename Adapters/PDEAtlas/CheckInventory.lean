import Lean
import Adapters.PDEAtlas.AmplitudeEnergy
import Adapters.PDEAtlas.AreaPieces
import Adapters.PDEAtlas.Betti
import Adapters.PDEAtlas.BoundedFamily
import Adapters.PDEAtlas.Chart
import Adapters.PDEAtlas.ChartArea
import Adapters.PDEAtlas.CutoffEnergy
import Adapters.PDEAtlas.FiniteStrips
import Adapters.PDEAtlas.Geometry
import Adapters.PDEAtlas.GlobalFlux
import Adapters.PDEAtlas.Glue
import Adapters.PDEAtlas.Graph
import Adapters.PDEAtlas.GraphEnergy
import Adapters.PDEAtlas.LayerApproximation
import Adapters.PDEAtlas.LayerCover
import Adapters.PDEAtlas.Lipschitz
import Adapters.PDEAtlas.LipschitzBetti
import Adapters.PDEAtlas.LipschitzGeometry
import Adapters.PDEAtlas.LipschitzTrace
import Adapters.PDEAtlas.MixedBetti
import Adapters.PDEAtlas.MixedDensity
import Adapters.PDEAtlas.Overlap
import Adapters.PDEAtlas.PatchArea
import Adapters.PDEAtlas.StripBound
import Adapters.PDEAtlas.StripChart
import Adapters.PDEAtlas.StripGeometry
import Adapters.PDEAtlas.Trace
import Adapters.PDEAtlas.TraceEstimate

open Lean Elab Command
set_option maxHeartbeats 0

/-- Audit authored declarations across all optional adapter modules,
including private lemmas absent from the core import inventory. -/
private def adapterDeclaration (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some i => (`Adapters.PDEAtlas).isPrefixOf env.allImportedModuleNames[i.toNat]!
  | none => false

run_cmd do
  let env ← getEnv
  let ds := env.constants.fold (init := #[]) fun acc name info =>
    if adapterDeclaration env name then acc.push (name,info) else acc
  let mut count : Nat := 0
  let mut proofs : Nat := 0
  for (name,info) in ds do
    if (← findDeclarationRangesCore? name).isNone then continue
    match info with
    | .thmInfo _ => proofs := proofs + 1
    | .defnInfo _ | .opaqueInfo _ | .inductInfo _ | .axiomInfo _ => pure ()
    | _ => continue
    count := count + 1
    for a in ← collectAxioms name do
      unless a == `propext || a == `Classical.choice || a == `Quot.sound do
        throwError "Unexpected axiom {a} in {name}"
  if proofs == 0 then throwError "Empty adapter inventory"
  logInfo m!"BOUNDARY_INVENTORY {count} declarations, {proofs} theorems"
