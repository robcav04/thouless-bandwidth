import HarperSquare.ProveWalk.FreeSquareFlow
import HarperSquare.PreprintSquareCurve

/-! Lemma 6.4(ii): map the actual free-square image
coordinates to the explicit quartic compactification, using exactly
the radical defined in the printed proof. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

def squareRadical (p : TimePair) : ℂ :=
  Complex.I/2*(1+p.1^2)*(p.2-p.2⁻¹)

def squareQuarticCoordinates (p : TimePair) : TimePair := (p.1,squareRadical p)

lemma squareRadical_equation (x : ℝ) (p : TimePair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hlevel : squareLevel p = (x:ℂ)) :
    (squareRadical p)^2 = Preprint.squareQuartic x p.1 := by
  have hlinear : (1+p.1^2)*(p.2+p.2⁻¹) = 4*(x:ℂ)*p.1 := by
    unfold squareLevel hop at hlevel
    linear_combination (norm := (field_simp [hp.1] <;> ring)) (4*p.1)*hlevel
  have hs := congrArg (fun w : ℂ => w^2) hlinear
  unfold squareRadical Preprint.squareQuartic
  linear_combination (norm :=
    (field_simp [hp.2] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring)) (-1/4:ℂ)*hs

lemma squareRadical_fst_velocity (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    (Preprint.flowVelocity freeFlux p).1 = squareRadical p/2 := by
  rw [← freeFlux_velocity p hp]
  unfold hamiltonianVelocity
  rw [squareDifferential_snd p hp]
  dsimp only
  unfold squareRadical hop
  field_simp [hp.1,hp.2]
  ring

lemma squareRadical_analytic (p : TimePair) (hp : p.2 ≠ 0) :
    AnalyticAt ℂ squareRadical p := by
  exact (analyticAt_const.mul (analyticAt_const.add (analyticAt_fst.pow 2))).mul
    (analyticAt_snd.sub (analyticAt_snd.inv hp))

def squareImagePatch (x : ℝ) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (hlevel : squareLevel p = (x:ℂ)) : Preprint.SquarePatch x :=
  ⟨squareQuarticCoordinates p,squareRadical_equation x p hp hlevel⟩

end HarperSquare.ProveWalk
