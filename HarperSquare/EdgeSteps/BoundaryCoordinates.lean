import HarperSquare.ProveResults.RateComplex

noncomputable section
open scoped Topology
open Complex Set
namespace HarperSquare.EdgeSteps

/-- The homogeneous boundary level coordinate. The pair (1,0) denotes
infinity; it is deliberately not interpreted by totalised field division. -/
def boundaryLevelPair (β : ℝ) : ℂ × ℂ := (1, (Real.cos β : ℂ))

/-- The boundary identity preceding Proposition 9.2, before division.
It remains valid at the two points mapping to infinity. -/
lemma boundary_level_denominator (β : ℝ) :
    1+(phase β)^2 = 2*phase β*(Real.cos β : ℂ) := by
  apply Complex.ext <;>
    simp [phase, Complex.exp_re, Complex.exp_im, pow_two,
      Complex.cos_ofReal_re,Complex.cos_ofReal_im] <;>
    nlinarith [Real.sin_sq_add_cos_sq β]

/-- Both conjugate boundary points have exterior level sec β. -/
lemma boundary_level_value (β : ℝ) (hβ : Real.cos β ≠ 0) :
    ProveResults.complexDiskLevel (phase β) = (1/(Real.cos β) : ℝ) := by
  rw [ProveResults.complexDiskLevel, boundary_level_denominator]
  have hp : phase β ≠ 0 := Complex.exp_ne_zero _
  have hc : (Real.cos β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  push_cast
  field_simp

lemma conjugate_boundary_level (β : ℝ) (hβ : Real.cos β ≠ 0) :
    ProveResults.complexDiskLevel (phase (-β)) = (1/(Real.cos β) : ℝ) := by
  simpa using boundary_level_value (-β) (by simpa using hβ)

/-- Reciprocal level zero is the homogeneous value infinity, as in the
statement of Proposition 9.2; no assertion about 1/0 in ℝ is made. -/
lemma reciprocal_zero_at_infinity : boundaryLevelPair (Real.pi/2) = (1,0) := by
  simp [boundaryLevelPair]

lemma boundary_tip_values : boundaryLevelPair 0 = (1,1) ∧
    boundaryLevelPair Real.pi = (1,-1) := by
  simp [boundaryLevelPair]

/-- The full unit-circle boundary map, in reciprocal homogeneous
coordinates. This includes the points at infinity. -/
lemma unit_circle_boundary (d : ℂ) (hd : ‖d‖ = 1) :
    d.re ∈ closedBand ∧ 1+d^2 = 2*d*(d.re:ℂ) := by
  have hs := Complex.sq_norm d
  rw [hd,one_pow,Complex.normSq_apply] at hs
  constructor
  · apply abs_le.mp
    exact (Complex.abs_re_le_norm d).trans_eq hd
  · apply Complex.ext <;> simp [pow_two] <;> nlinarith

lemma unit_circle_boundary_onto (lam : ℝ) (hlam : lam ∈ closedBand) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ d.re = lam ∧ 1+d^2 = 2*d*(lam:ℂ) := by
  refine ⟨phase (Real.arccos lam),by simp [phase],?_,?_⟩
  · simp [phase,Complex.exp_re,Real.cos_arccos hlam.1 hlam.2]
  · simpa only [Real.cos_arccos hlam.1 hlam.2] using boundary_level_denominator (Real.arccos lam)

lemma unit_circle_exterior_value (d : ℂ) (hd : ‖d‖ = 1) (hre : d.re ≠ 0) :
    ProveResults.complexDiskLevel d = (1/d.re:ℝ) := by
  have hdn : d ≠ 0 := by intro he; simp [he] at hd
  rw [ProveResults.complexDiskLevel,(unit_circle_boundary d hd).2]
  push_cast
  field_simp

lemma unit_circle_infinity_iff (d : ℂ) (hd : ‖d‖ = 1) :
    d.re = 0 ↔ d = Complex.I ∨ d = -Complex.I := by
  constructor
  · intro hre
    have hs := Complex.sq_norm d
    rw [hd,one_pow,Complex.normSq_apply,hre] at hs
    have hi : d.im = 1 ∨ d.im = -1 := by
      have hf : (d.im-1)*(d.im+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hf with h | h
      · left; linarith
      · right; linarith
    rcases hi with hi | hi
    · left; apply Complex.ext <;> simp [hre,hi]
    · right; apply Complex.ext <;> simp [hre,hi]
  · rintro (rfl | rfl) <;> simp

/-- The angular Jacobian in the boundary readout following Proposition
9.4: |dβ|/π=|dλ|/(π sqrt(1-λ²)), λ=cos β. -/
lemma boundary_angle_jacobian (lam : ℝ) (hlam : |lam| < 1) :
    |deriv Real.arccos lam|/Real.pi = 1/(Real.pi*Real.sqrt (1-lam^2)) := by
  have hs : 0 < Real.sqrt (1-lam^2) := Real.sqrt_pos.mpr
    (by nlinarith [(sq_lt_one_iff_abs_lt_one lam).mpr hlam])
  rw [(Real.hasDerivAt_arccos (by linarith [(abs_lt.mp hlam).1] : lam ≠ -1)
    (abs_lt.mp hlam).2.ne).deriv]
  simp [abs_div,abs_neg,abs_inv,abs_of_pos hs,abs_of_pos (inv_pos.mpr hs),div_eq_mul_inv]
  <;> ring

/-- Real-diameter Poisson kernel under x=2d/(1+d²), lam=cos β:
the boundary introduction immediately before Proposition 9.2. -/
lemma boundary_poisson_kernel (d lam : ℝ) (hd : |d| < 1) :
    (1-d^2)/(1-2*d*lam+d^2) =
      Real.sqrt (1-(ProveResults.diskLevel d)^2)/(1-lam*ProveResults.diskLevel d) := by
  have hden : 1+d^2 ≠ 0 := by positivity
  rw [ProveResults.diskLevel_weight d hd, ProveResults.diskLevel]
  rw [show 1-lam*(2*d/(1+d^2)) = (1-2*d*lam+d^2)/(1+d^2) by field_simp; ring]
  exact (div_div_div_cancel_right₀ hden _ _).symm

end HarperSquare.EdgeSteps
