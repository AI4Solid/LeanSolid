# Boundary analysis integration log

## Source baseline

LeanSolid worktree based on ae7ba30 with existing local changes. Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 match [PDEAtlas](https://github.com/lean-dojo/PDEAtlas/tree/5667695a5658fd715b2b0066e961f33fe056b258). Its manifest pins [SymLean](https://github.com/lean-dojo/SymLean/tree/27d1ee4cf3ecfca6255ab19679a7850be10caa10). Both use Apache 2.0 with the exceptions described in the [PDEAtlas NOTICE](https://github.com/lean-dojo/PDEAtlas/blob/5667695a5658fd715b2b0066e961f33fe056b258/NOTICE).

The isolated check reads five upstream targets, including the graph-to-atlas construction. The static import traversal found 217 PDE modules and 101 CAS modules. The 217 PDE source blobs match the Git tree, carry Apache headers and have no overlap with the 42 paths listed as exceptions. Avoid the umbrella PDE import. Only the checked subset is needed. The CAS tactic uses proof terms and kernel checks. Static checks do not substitute for the printed axiom report.

## Proof dependencies

- A bounded open set with local linear coordinates exhibiting a C¹ epigraph satisfies HasC1GraphBoundary. GraphConstruction builds a C1ExtensionAtlas from these hypotheses. The separate atlas type contains global chart representatives, bounds and cutoffs. Requiring this type as a user input would hide an obligation.
- Surface measure is Euclidean Hausdorff measure restricted to the frontier. The unit normal lives on the frontier subtype. Scalar Gauss–Green applies to globally C¹ functions and any constant direction.
- LeanSolid.Math.GaussBoundary packages the output of a geometry proof. BoundaryLayers.toGaussBoundary preserves the approximation route. BoundaryCoordinates transports the measure, normal, and directional derivative using the existing coordinate map. The Cartesian norm is not asserted to be Euclidean.
- The graph map uses the displacement component for the zero row and its gradient components for first rows. Closedness of the weak graph transports membership from smooth jets to their closure. Only the direction into the weak graph is required.
- The classical trace rule in Trace.C1.FiniteExponentOperator applies to compactly supported smooth functions. Use the cutoff in DistributionTheory.TestFunction.CompactCutoff equal to one near the compact closure, and verify equality of all graph rows.

## Reproduction

From the repository root, run the following with Python 3.10 or later, Lake and the pinned Lean toolchain.

    python scripts/check_boundary_adapter.py

The script fetches the two commit archives from GitHub and checks their SHA-256 digests before extracting selected sources. An offline cache can be supplied with `--cache DIR` containing `PDEAtlas-5667695.zip` and `SymLean-27d1ee4.zip`. Use `--work DIR` only for a dedicated build directory. Its default is `.lake/atlas`. The isolated Lake package uses the root Mathlib lock and a local build configuration. The adapter remains separate from the default `import LeanSolid`. For direct Lean use after the check, add the absolute path of `.lake/atlas/.lake/build/lib/lean` to LEAN_PATH, then use `lake env lean` with `import Adapters.PDEAtlas.Betti`.

The checked source closure comprises 217 PDEAtlas and 101 SymLean files. The audit scripts verify the imported signatures and printed axioms of selected results, including both Betti entry points. The checks passed locally with the pinned files and only propext, Classical.choice and Quot.sound. CheckBall proves the graph condition for balls of positive radius in dimension three from a regular level set and checks specialization of the two entry points on the unit ball. It does not solve a particular loading problem.

## Current scope

| Import after the isolated build | Result | Geometric hypotheses |
| --- | --- | --- |
| `Adapters.PDEAtlas.Betti` | C¹ surface reciprocity and the body-force extension | Bounded open body with local C¹ graph boundary |
| `Adapters.PDEAtlas.LipschitzBetti` | Surface, body-force and supported reciprocity | Bounded open body with local Lipschitz graphs. Supported work uses a measurable traction patch and eliminates reactions by the zero trace. |
| `Adapters.PDEAtlas.ChartArea` | Identification of the constructed surface measure with normalized Hausdorff measure | Positive ambient dimension |
| `Adapters.PDEAtlas.FiniteStrips` | `LeanSolid.PDEAtlas.lipschitz_mixed_density` in the restricted trace kernel | Lipschitz body, closed displacement part D, quadratic interface volume bound |
| `Adapters.PDEAtlas.MixedBetti` | `LeanSolid.PDEAtlas.Lipschitz.betti_mixed_by_density` | Same assumptions as the density theorem |

The interface condition bounds the volume of points inside the body within distance t of both D and its relative complement by C t² for all sufficiently small positive t. It does not follow from the domain hypothesis alone. The density proof chooses an amplitude cutoff, controls the trace on D, covers the layer with finitely many vertical strips and the interface tube, and uses a Hilbert space closure argument. The test space is defined by vanishing trace. No density, work identity or solution existence hypothesis enters the geometry. Both load cases still require equilibrated stresses representing the constitutive law, and the material must satisfy major symmetry.

## Verification record, 2026-12-13

The following checks passed from the repository root.

```sh
lake build
lake env lean tests/imports/Betti.lean
lake env lean tests/imports/Stiffness.lean
python scripts/check_public.py
lake env lean scripts/AuditPremises.lean
python scripts/update_metrics.py --check
python scripts/check_boundary_adapter.py --cache .. --work ../atlasAudit
```

The last command uses the two pinned archives in the parent directory. Omit both options for the default online setup. The local run checked 56 files sequentially, then ran the new CheckInventory separately on the rebuilt modules. The script now includes that final step and explicitly builds the additional core imports checked separately in this run. All 57 logs were compared with their source timestamps. The 117 printed axiom reports and the joint inventory of 175 authored declarations across 28 implementation modules (93 theorems) passed the three-axiom restriction. The combined import caught a duplicate graph-point name missed by individual imports. The strip map is now named `stripFoot`.

The core inventory has 2,856 checked theorem declarations including private results. Of these, 2,522 public entries also passed individual axiom printing. The premise screen reported no direct repeated conclusion or syntactically reflexive equality. It cannot exclude semantic circularity by itself. Inspection of CauchyState confirms global C¹ stress representatives, a.e. symmetry, local balance and prescribed traction. RepresentsStress identifies constitutive stress a.e. The mixed proof term invokes betti_from_cauchy with lipschitz_mixed_density. Neither a work identity nor a density premise is supplied by the caller.

Regenerate the local site with `python scripts/generate_library_map.py`, `python scripts/generate_landmark_page.py` and `python scripts/update_metrics.py`. The map includes all 339 core modules. The isolated adapter inventory is separate.

## Development history

The following notes record intermediate checks and outstanding obligations at each stage. The final entries cover the finite-strip proof and its application to Betti.

CutoffEnergy transfers the Euclidean pointwise mask estimates to the Cartesian smooth jet. If each component has squared mass at most M r² in the 4r layer, the squared L² displacement error is at most n M r² and the masked jet has squared norm at most twice the original squared norm plus 2 n² M. This is conditional on the layer estimate. The remaining geometric argument must control the mass on both the supported part of each graph and the interface neighborhood.

DistanceCutoff constructs a smooth mask by convolving a clipped distance ramp with a normalized bump. The mask lies in [0,1], vanishes at distance ≤ r and is one at distance ≥ 4r. Its derivative norm is at most 1/r. The pointwise squared value error is bounded by the squared field restricted to this layer. The product-rule term for unit directions has the same bound times 1/r². All four declarations passed the expanded CheckMixedDensity import. The remaining estimate needs O(r²) control of the integrated squared displacement in the layer, including the interface contribution. No density result follows from the mask by itself.

The integrated adapter run through CheckChartArea exited successfully. The subsequent CheckMixedDensity and CheckStripChart modules passed separate strict imports with only propext, Classical.choice and Quot.sound. Both are now registered for the next integrated run.

The reverse inclusion into the smooth supported closure remains open. BoundedApproximation proves a Hilbert space criterion by approximating an orthogonal test with the range of the adjoint of an injection. In MixedDensity, uniqueness of weak derivatives on open sets makes the bulk displacement projection injective. Thus, for each member of the actual trace kernel, it suffices to approximate its displacement in L² by smooth supported fields with a common H¹ bound. This yields strong density of the linear trial space without asserting strong convergence of that particular family. The bound and approximation are still obligations.

StripMass and StripChart bound the squared L² mass in a vertical layer of thickness L by twice L times the squared base trace integral plus four times L² times the squared vertical derivative integral. The base measure includes the linear volume factor. To apply this on the support interior one needs a strip lying inside the body and the trace error on the supported base. Near the interface a separate estimate is required. An interior cutoff such as PDEAtlas `cutoffCLM_mem_H10` requires its entire support inside the domain, which cannot retain arbitrary free-boundary data. The five CheckMixedDensity axiom reports passed separately.

CheckChartArea passed strict compilation and six independent axiom reports. For ambient dimension m + 1, `lipschitz_surface_eq_hausdorff` identifies the actual surface field of `lipschitz_boundary` with normalized Euclidean m-dimensional Hausdorff measure restricted to the frontier. The proof uses the determinant of the inverse chart matrix, the pinned PDEAtlas tangent determinant identity, Rademacher, and finite-cover equality of measure restrictions. The extended structure keeps the frontier support and local area equalities. All three Lipschitz Betti declarations were rebuilt and independently rechecked after the structure change. The earlier successful complete adapter run ended at CheckLipschitzBetti and preceded the area modules.

AreaPieces extends the area comparison to injective Lipschitz parametrizations whose derivative is injective at differentiability points of the measured set. It adapts the density-point argument of Mathlib `MeasureTheory/Function/Jacobian.lean` (Sébastien Gouëzel, Apache 2.0, pinned above) to rectangular derivatives and the pinned PDEAtlas `AreaFormula/{LinearApproximation,Localization,C1}` estimates to measurable pieces. Countable linear approximation replaces strict differentiation. Rademacher and the Lipschitz Hausdorff bound remove the exceptional set. All six CheckAreaPieces reports passed separately. ChartArea supplies the conversion from the parameter Jacobian to the chart base Haar factor times the physical conormal norm.

TraceEstimate uses the transverse direction on each graph and the global flux of the squared test. Compact localization controls the cutoff derivative with a uniform constant. GraphEnergy identifies the directional row with a finite linear combination of the stored L² derivatives and bounds the squared surface integral by a constant times the squared jet norm. LipschitzTrace extends each coordinate by density using LeanSolid's `existsUnique_continuous_trace` and checks smooth restriction. The same measure supplies both the trace and the Gauss boundary in `lipschitz_boundary`.

The isolated `LeanSolid.PDEAtlas.Lipschitz` namespace now provides `betti_body_surface`, `betti_surface_smooth` and `betti_supported`. All three passed independent import and axiom checks. Their types take open, bounded, local Lipschitz graph hypotheses and mechanical data. The support argument uses reactions and leaves mixed smooth density open. ChartArea proves the independent identification with normalized Euclidean Hausdorff measure in positive ambient dimension.

GlobalFlux proves `lipschitz_gauss_green` from openness, boundedness and local Lipschitz epigraphs. It uses PDEAtlas compact cutoffs and the whole-space derivative integral. Finite induction removes one patch at a time from the support on the compact closure. The resulting measure and normal work simultaneously for all C¹ scalar tests and constant directions. LipschitzGeometry transports the formula to Cartesian coordinates with measurable normals, giving the existing `GaussBoundary.green` integration-by-parts result. Both standalone checks (CheckGlobalFlux and CheckLipschitzGeometry) passed with the three permitted axioms. These checks do not establish a continuous H¹ trace or mixed density.

In Overlap, local flux tests identify the two vector densities relative to the sum of the restricted measures. Unit length recovers equality of area measures, and positivity of the Radon–Nikodym derivative gives equality of normals almost everywhere. CheckOverlap passed all four axiom checks. Glue constructs a finite measure and measurable normal by adjoining each new patch only after restricting the previous data to its complement. The theorem `lipschitz_surface` uses only openness, boundedness and local Lipschitz graphs. Its output agrees locally with graph data around each frontier point. The two Glue declarations passed standalone audit.

The PatchArea adapter constructs a **local** area measure by pushing forward chart base measure weighted by the norm of the Euclidean Riesz representative of the conormal. Normalization gives a measurable unit vector with positive pairing against the downward chart direction and zero pairing against formal graph tangents. At nondifferentiability points this is only a representative. The extended graph measure is concentrated on the frontier inside the patch. For C¹ tests compactly supported there, `integral_patch_flux` recovers the physical directional derivative integral. The eight CheckPatchArea axiom reports passed separately with the three permitted axioms. See ChartArea for the identification with Hausdorff measure.

`HasLipschitzGraphBoundary.finite_cover` extracts finitely many open patches by compactness. For an open body, `LipschitzPatch.frontier_iff` identifies the graph with the frontier inside each patch. The Chart adapter absorbs the linear volume factor into base Haar measure via `chartBase_prod`. Its local flux and trace estimates hold on the actual body for compactly supported C¹ functions whose support lies where the epigraph description holds. The five coordinate declarations passed standalone axiom checks. The chart and finite cover checks passed in the pinned adapter run (through CheckChart).

The local estimate `integral_graph_sq_le` bounds the squared boundary values integrated against **base measure** by the epigraph integral of the squared function plus its squared vertical derivative. It applies to compactly supported C¹ tests. It follows by applying the signed formula to the square in direction (0, −1). The four declarations in CheckLipschitz passed standalone import and axiom checks. This estimate still needs localization and the change from base measure to surface measure.

The C¹ results require a bounded open body, local graph data, stress regularity, symmetric stress, constitutive identification, material major symmetry and the local equilibrium and traction equations. The geometry and trace are constructed. The full-load weak result uses density of smooth jets in the LeanSolid graph. No equivalence to every weak Sobolev model is claimed.

For mixed supports, distinguish the actual trace kernel and the closure of smooth fields vanishing on the support. [Brewster, D. Mitrea, I. Mitrea and M. Mitrea, Theorem 4.6](https://arxiv.org/pdf/1208.4177#page=30) treats closed Ahlfors-regular sets, local extension geometry and vanishing traces of whole-space extensions. Applying that result would also require identifying those traces with the constructed boundary operator. An arbitrary measurable partition alone does not supply these hypotheses.

The C¹ adapter also checks `betti_supported`. For a measurable traction patch, the support space is the closed kernel of the trace restricted to its complement. Full-boundary work uses the stress-derived reaction there, whose pairing with a supported test field vanishes. This gives reciprocity without assuming mixed smooth density. Only the inclusion of the smooth closure into the kernel has been proved.

Local scalar Lipschitz heights admit global Lipschitz extensions by McShane. In `Adapters/PDEAtlas/Lipschitz.lean`, `integral_epigraph_lipschitz` adapts the pinned PDEAtlas Epigraph and HalfSpace proofs. For compactly supported C¹ tests it gives the directional flux over the strict epigraph with weight Dg(v) − r against base measure. Rademacher and horizontal slices handle the tangential derivative. The vertical calculation uses bounded measurable weights. CheckLipschitz audits this formula and its two LeanSolid integration lemmas. The continuous trace on the LeanSolid graph is constructed in LipschitzTrace.

The two-scale criterion `mem_closure_of_paired_image` and its application
`dense_supported_of_paired_bulk` passed individual import and axiom checks.
For each outer bulk tolerance choose a bound B. At every inner tolerance
one needs a smooth field a with a uniform H¹ bound and a supported smooth
field b with H¹ bound B. The bulk errors u−a and a−b must meet the outer
and inner tolerances respectively. This permits amplitude truncation before
the boundary cutoff. Constructing these pairs from mixed geometry remains open.
Recheck with `lake env lean -DwarningAsError=true Adapters/PDEAtlas/CheckMixedDensity.lean`
using the isolated LEAN_PATH after building the adapter.

`LayerApproximation.dense_supported_of_layer` (namespace `LeanSolid.PDEAtlas`)
constructs the supported member of each pair by a smooth distance cutoff.
The remaining input is an unmasked smooth family at every sufficiently
small positive radius with uniform graph norm, prescribed bulk tolerance
and component layer masses bounded by M r². M may depend on that tolerance.
The independent CheckLayerApproximation import passed with only propext,
Classical.choice and Quot.sound. The general geometric layer estimate
and amplitude truncation are still required.

AmplitudeCutoff constructs smooth scalar maps equal to the identity on
[−k,k], bounded by 2k and Lipschitz with a common constant C.
AmplitudeEnergy proves the componentwise composition bounds in bulk L²
(distance multiplier C) and on the full smooth graph (norm multiplier 1+C).
The independent CheckAmplitudeEnergy import passed with standard axioms.
Choosing k for a prescribed bulk tolerance and bounding the mixed layer
mass for the resulting smooth family remain to be connected.

BoundedFamily now fixes a height using a single smooth reference field
on the compact closure. For a true kernel element, bounded_small_trace
gives smooth approximants with uniform graph bound R, amplitude bound K
depending only on bulk tolerance, and squared trace integral on the
displacement part at most any prescribed r > 0. No smallness is required
on the traction patch. dense_supported_of_strip_control reduces density
to a uniform quadratic layer bound for each such smooth field. This last
estimate still requires the finite chart and interface argument.
CheckBoundedFamily passed independently with only the three standard axioms.

LayerCover uses the intersection of Ω with the open t-neighborhoods of D
and ∂Ω ∖ D. QuadraticInterface requires its volume to be at most C t²
for all sufficiently small positive t. This is an explicit assumption
on the partition, not a consequence claimed for arbitrary Lipschitz domains.
For bounded amplitude, mixedTube_mass bounds the contribution at t=Lr.
quadratic_layer_of_cover adds the estimates of finitely many possibly
overlapping strips. The actual strips must still be constructed from local
graphs, with the base and derivative integrals controlled uniformly.
The independent CheckLayerCover import and three axiom checks passed.

StripBound proves base_mass_le_surface by bounding the inverse graph
density using the vertical chart direction. patchStrip_bound combines it
with stripChart_mass and graph_energy. For a compact base inside a chart
and strip contained in Ω, a squared surface trace integral ≤ r and a
uniform graph norm bound imply strip mass ≤ A r² uniformly in the field
component. CheckStripBound passed independently. The finite geometry
construction and transfer of restricted Cartesian trace remain open.

StripGeometry now constructs the compact base inside each graph patch
for a closed displacement part D contained in the frontier. For small r,
points of Ω within 5r of a support point in the shrunken neighborhood
belong to the strip or to the mixed tube. strip_inside gives containment
of the strip for sufficiently small r. An initial build selected the
previous source by mistake. After correcting the file and rebuilding,
CheckStripGeometry independently printed local_strip_cover and checked
the five new theorems with only the standard axioms. Global finite
selection and the Cartesian restricted trace transfer remain open.

FiniteStrips closes the finite-cover and restricted-trace steps. For an
open bounded Lipschitz graph domain and a closed D ⊆ ∂Ω satisfying
QuadraticInterface, lipschitz_mixed_density proves density of SmoothTest
in the actual supportKernel for Γ = (coordinates '' D)ᶜ. The empty D
case uses free approximation directly. MixedBetti supplies
Lipschitz.betti_mixed_by_density via betti_from_cauchy. Independent imports
and axiom checks passed for all four results. CheckMixedBetti prints the
proof term showing the density invocation. This claim about density does
not extend to arbitrary measurable partitions.
