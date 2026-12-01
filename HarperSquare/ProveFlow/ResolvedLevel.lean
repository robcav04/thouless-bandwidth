import HarperSquare.Core
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! The resolved level for Proposition 7.2, Steps 1–3. The two slope
coordinates separate the stopped branches, and the two channel coordinates
retain the finite nonzero one-channel states. The ambient product is compact
Hausdorff, so taking the closure supplies compactness without quotient choices.
The chart cover and its compatibility are proved in `LevelAtlas` and `ChartGerms`. -/
noncomputable section
open Set Filter
open scoped Topology
namespace HarperSquare.ProveFlow

def TorusLevel (f : Flux) (x : ℝ) :=
  {p : ℂ × ℂ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ D f p.1 p.2 = (4*x:ℂ)}

abbrev ResolvedState := Fin 6 → OnePoint ℂ

def levelState (f : Flux) (u z : ℂ) : ResolvedState :=
  ![(u : OnePoint ℂ),(z : OnePoint ℂ),
    ((u*(z^2+1):ℂ) : OnePoint ℂ),
    (((z^2+(reciprocityPhase f)^2)/u:ℂ) : OnePoint ℂ),
    ((r u/z:ℂ) : OnePoint ℂ),((r u*z:ℂ) : OnePoint ℂ)]

def resolvedLevelSet (f : Flux) (x : ℝ) : Set ResolvedState :=
  closure (range (fun p : TorusLevel f x => levelState f p.val.1 p.val.2))

abbrev ResolvedLevel (f : Flux) (x : ℝ) := resolvedLevelSet f x

instance resolvedLevel_compact (f : Flux) (x : ℝ) : CompactSpace (ResolvedLevel f x) :=
  isCompact_iff_compactSpace.mp (show IsClosed (resolvedLevelSet f x) from isClosed_closure).isCompact

instance resolvedLevel_t2 (f : Flux) (x : ℝ) : T2Space (ResolvedLevel f x) :=
  inferInstanceAs (T2Space {a : ResolvedState // a ∈ resolvedLevelSet f x})

def torusState (f : Flux) (x : ℝ) : TorusLevel f x → ResolvedLevel f x :=
  inclusion subset_closure ∘ rangeFactorization (fun p : TorusLevel f x => levelState f p.val.1 p.val.2)

end HarperSquare.ProveFlow
