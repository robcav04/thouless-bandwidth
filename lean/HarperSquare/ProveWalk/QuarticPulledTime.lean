import HarperSquare.ProveWalk.SquareTimeAdvance
import HarperSquare.ProveWalk.SquareRadicalVelocity

/-! Proposition 6.5, Steps 1--3: pull an actual quartic
time differential back through the printed radical map. Its value
on the actual one-site velocity is one, so these are admissible
provided time forms in the node-image time-sum identity. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

def quarticPulledTime {x : ℝ} (C : SquareCurveTimeChart x) (p : TimePair) :
    TimePair →L[ℂ] ℂ :=
  (fderiv ℂ C.affine.time (squareQuarticCoordinates p)).comp (fderiv ℂ squareQuarticCoordinates p)

lemma quartic_pulled_time_dual {x : ℝ} (C : SquareCurveTimeChart x) (hs : C.side = true)
    (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hlevel : squareLevel p = (x:ℂ))
    (hsource : Preprint.squarePatchMap x true (squareImagePatch x p hp hlevel) ∈ C.chart.source) :
    quarticPulledTime C p (Preprint.flowVelocity freeFlux p) = 1 := by
  let q := squareImagePatch x p hp hlevel
  have hm : Preprint.squarePatchMap x C.side q = Preprint.squarePatchMap x true q :=
    congrArg (fun side => Preprint.squarePatchMap x side q) hs
  have hq : Preprint.squarePatchMap x C.side q ∈ C.chart.source := by
    rw [hm]
    exact hsource
  have hqsrc := (C.affine_time_evaluation q hq).1
  have hdual := C.affine.dual q hqsrc
  change fderiv ℂ C.affine.time (squareQuarticCoordinates p)
    (Preprint.squareVelocity x C.side (squareQuarticCoordinates p)) = 1 at hdual
  change fderiv ℂ C.affine.time (squareQuarticCoordinates p)
    (fderiv ℂ squareQuarticCoordinates p (Preprint.flowVelocity freeFlux p)) = 1
  rw [squareQuarticCoordinates_velocity x p hp hlevel]
  have hv : Preprint.squareVelocity x C.side (squareQuarticCoordinates p) =
      Preprint.squareVelocity x true (squareQuarticCoordinates p) :=
    congrArg (fun side => Preprint.squareVelocity x side (squareQuarticCoordinates p)) hs
  have he := congrArg (fun v : TimePair => fderiv ℂ C.affine.time (squareQuarticCoordinates p) v) hv
  exact he.symm.trans hdual

lemma quartic_pulled_time_derivative {x : ℝ} (C : SquareCurveTimeChart x) (p : TimePair)
    (hp : p.2 ≠ 0) (hT : AnalyticAt ℂ C.affine.time (squareQuarticCoordinates p)) :
    HasFDerivAt (fun s : TimePair => C.affine.time (squareQuarticCoordinates s))
      (quarticPulledTime C p) p := by
  have hJ : AnalyticAt ℂ squareQuarticCoordinates p :=
    analyticAt_fst.prod (squareRadical_analytic p hp)
  exact hT.differentiableAt.hasFDerivAt.comp p hJ.differentiableAt.hasFDerivAt

end HarperSquare.ProveWalk
