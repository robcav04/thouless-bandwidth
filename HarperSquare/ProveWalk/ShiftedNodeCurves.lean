import HarperSquare.ProveWalk.ShiftedNodeLevels
import HarperSquare.ProveWalk.SquareCurveImages

/-! Proposition 6.5, Step 2: every actual node-image
path is continuous on its valid chart neighborhoods in the concrete
compact quartic. These neighborhoods are used for finite subdivision. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

def shiftedNodeCurve {f : Flux} {t : ℝ} {C : IncreasingBranches f t}
    (x : ℝ) (S : BranchStrip C) (j : Fin f.q) (h : ℝ) (a b : TimePair → ℂ)
    (k : ℝ) : Preprint.SquareCurve x :=
  guardedSquareCurve x (squareQuarticCoordinates (a (shiftedSource S j h k),b (shiftedSource S j h k)))

lemma shifted_node_curve_continuousAt {f : Flux} {x : ℝ} {C : IncreasingBranches f (4*x)}
    (S : BranchStrip C) (ht : |4*x| < 4) (j : Fin f.q) (h k : ℝ)
    (hw : (k:ℂ)+h*Complex.I ∈ branchStripInterior S) (hh : h ≠ 0)
    (η A B : Fin (2*f.q-1) → TimePair → ℂ)
    (hpacket : NodeImagePacket f (shiftedSource S j h k) η A B) (i : Fin (2*f.q-1))
    (hmap : Continuous (Preprint.squarePatchMap x true)) :
    ContinuousAt (shiftedNodeCurve x S j h (A i) (B i)) k := by
  let γ := shiftedSource S j h
  let node : ℝ → TimePair := fun s => (A i (γ s),B i (γ s))
  let φ : ℝ → TimePair := fun s => squareQuarticCoordinates (node s)
  have hγ : ContinuousAt γ k := (S.shifted_analytic j h k hw hh).continuousAt
  have ha : ContinuousAt (fun s : ℝ => A i (γ s)) k :=
    ContinuousAt.comp (f := γ) (g := A i) (x := k) (hpacket.2.2 i).1.continuousAt hγ
  have hb : ContinuousAt (fun s : ℝ => B i (γ s)) k :=
    ContinuousAt.comp (f := γ) (g := B i) (x := k) (hpacket.2.2 i).2.1.continuousAt hγ
  have hn : ContinuousAt node k := ha.prodMk hb
  have hJ : ContinuousAt squareQuarticCoordinates (node k) :=
    (show AnalyticAt ℂ squareQuarticCoordinates (node k) from
      analyticAt_fst.prod (squareRadical_analytic _ (hpacket.2.2 i).2.2.2.1)).continuousAt
  have hφ : ContinuousAt φ k := ContinuousAt.comp (f := node) (g := squareQuarticCoordinates) (x := k) hJ hn
  have hlevels := shifted_node_level_eventually S ht j h k hw hh η A B hpacket i
  have hquartic : ∀ᶠ s in 𝓝 k, (φ s).2^2 = Preprint.squareQuartic x (φ s).1 := by
    filter_upwards [hlevels] with s hs
    exact squareRadical_equation x (node s) ⟨hs.2.1,hs.2.2⟩ hs.1
  exact guarded_square_curve_continuousAt x φ k hφ hquartic hmap

end HarperSquare.ProveWalk
