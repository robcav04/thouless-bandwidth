import HarperSquare.ProveWalk.SquareRadical
import HarperSquare.ProveWalk.AnalyticDualTime

/-! Lemma 6.4(ii): the radical change of coordinates
carries the actual one-site Hamiltonian vector field to the stated
quartic vector field, including its branch points. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma squareRadical_fderiv (p v : TimePair) (hp : p.2 ≠ 0) :
    fderiv ℂ squareRadical p v = Complex.I/2*
      (2*p.1*v.1*(p.2-p.2⁻¹)+(1+p.1^2)*(1+(p.2^2)⁻¹)*v.2) := by
  let γ : ℂ → TimePair := fun t => (p.1+t*v.1,p.2+t*v.2)
  have hu : HasDerivAt (fun t : ℂ => p.1+t*v.1) v.1 0 := by
    simpa using! ((hasDerivAt_id (0:ℂ)).mul_const v.1).const_add p.1
  have hz : HasDerivAt (fun t : ℂ => p.2+t*v.2) v.2 0 := by
    simpa using! ((hasDerivAt_id (0:ℂ)).mul_const v.2).const_add p.2
  have hγ : HasDerivAt γ v 0 := hu.prodMk hz
  have hγ0 : γ 0 = p := by simp [γ]
  have hA : HasFDerivAt squareRadical (fderiv ℂ squareRadical p) (γ 0) := by
    rw [hγ0]
    exact (squareRadical_analytic p hp).differentiableAt.hasFDerivAt
  have hc := hA.comp_hasDerivAt 0 hγ
  have hd := ((hasDerivAt_const (0:ℂ) (Complex.I/2)).mul
    ((hasDerivAt_const (0:ℂ) (1:ℂ)).add (hu.pow 2))).mul
      (hz.sub (hz.inv (by simpa using hp)))
  have he := hc.unique hd
  calc
    _ = _ := he
    _ = _ := by
      simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.inv_apply,Pi.pow_apply,
        γ,zero_mul,add_zero,pow_one,show 2-1 = (1:ℕ) by decide]
      ring

lemma squareRadical_velocity (x : ℝ) (p : TimePair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hlevel : squareLevel p = (x:ℂ)) :
    fderiv ℂ squareRadical p (Preprint.flowVelocity freeFlux p) =
      p.1*(1+p.1^2)-2*(x:ℂ)^2*p.1 := by
  rw [squareRadical_fderiv p _ hp.2,freeAffineVelocity_eq p hp]
  dsimp only [freeAffineVelocity]
  have hlinear : (1+p.1^2)*(p.2+p.2⁻¹) = 4*(x:ℂ)*p.1 := by
    unfold squareLevel hop at hlevel
    linear_combination (norm := (field_simp [hp.1] <;> ring)) (4*p.1)*hlevel
  have hs := congrArg (fun w : ℂ => w^2) hlinear
  linear_combination (norm :=
    (field_simp [hp.1,hp.2] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring))
      (-1/(8*p.1))*hs

lemma squareQuarticCoordinates_velocity (x : ℝ) (p : TimePair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hlevel : squareLevel p = (x:ℂ)) :
    fderiv ℂ squareQuarticCoordinates p (Preprint.flowVelocity freeFlux p) =
      Preprint.squareVelocity x true (squareQuarticCoordinates p) := by
  have hD := (hasFDerivAt_fst (𝕜 := ℂ) (p := p)).prodMk
    (squareRadical_analytic p hp.2).differentiableAt.hasFDerivAt
  change HasFDerivAt squareQuarticCoordinates _ p at hD
  rw [hD.fderiv]
  apply Prod.ext
  · change (Preprint.flowVelocity freeFlux p).1 = squareRadical p/2
    exact squareRadical_fst_velocity p hp
  · change fderiv ℂ squareRadical p (Preprint.flowVelocity freeFlux p) =
      p.1*(1+p.1^2)-2*(x:ℂ)^2*p.1
    exact squareRadical_velocity x p hp hlevel

end HarperSquare.ProveWalk
