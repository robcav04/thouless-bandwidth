import HarperSquare.ProveEdges.ExteriorEnergy
import HarperSquare.ProveEdges.BandRootReal
import HarperSquare.ProveEdges.ImaginarySlope

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Polynomial Complex Set Filter
namespace HarperSquare.ProveEdges

lemma energyLevel_real (f : Flux) (E : ℝ) :
    energyLevel f (E:ℂ) = (((P f).eval E/4:ℝ):ℂ) := by
  have hr : ((P f).map Complex.ofRealHom).eval (E:ℂ) = (((P f).eval E:ℝ):ℂ) :=
    Polynomial.eval_map_apply Complex.ofRealHom E
  simp only [energyLevel, hr, Complex.ofReal_div, Complex.ofReal_ofNat]

lemma energyLevel_derivative (f : Flux) (E : ℝ) :
    HasDerivAt (energyLevel f) ((((P f).derivative.eval E/4:ℝ):ℂ)) (E:ℂ) := by
  have hr : ((P f).derivative.map Complex.ofRealHom).eval (E:ℂ) =
      (((P f).derivative.eval E:ℝ):ℂ) := Polynomial.eval_map_apply Complex.ofRealHom E
  convert! (((P f).map Complex.ofRealHom).hasDerivAt (E:ℂ)).div_const (4:ℂ) using 1
  simp only [derivative_map, hr, Complex.ofReal_div, Complex.ofReal_ofNat]

lemma energyLevel_im_slope (f : Flux) (w : ℂ) :
    4*(energyLevel f w).im = w.im*polynomialImSlope (P f) w := by
  rw [energyLevel]
  have hh := polynomial_im_eq_slope (P f) w
  norm_num [Complex.div_im, Complex.normSq_ofNat]
  nlinarith [hh]

/-- The boundary value of R_B(P(E)/4) from the upper ENERGY plane.
The sign of P' specifies which level-side boundary value is taken. -/
def energyBoundaryRoot (f : Flux) (w : ℂ) : ℂ :=
  if w.im = 0 ∧ |(P f).eval w.re/4| < 1 then
    Complex.I*(realSign ((P f).derivative.eval w.re):ℂ)*
      (Real.sqrt (1-((P f).eval w.re/4)^2):ℂ)
  else bandRoot (energyLevel f w)

def boundaryEnergyIntegrand (f : Flux) (x : ℝ) (w : ℂ) : ℂ :=
  ((energyLevel f w-(x:ℂ))*energyBoundaryRoot f w)⁻¹

lemma energyBoundaryRoot_upper (f : Flux) (w : ℂ) (hw : 0 < w.im) :
    energyBoundaryRoot f w = bandRoot (energyLevel f w) := by
  simp only [energyBoundaryRoot, hw.ne', false_and, if_false]

lemma boundaryEnergyIntegrand_upper (f : Flux) (x : ℝ) (w : ℂ) (hw : 0 < w.im) :
    boundaryEnergyIntegrand f x w = exteriorEnergyIntegrand f x w := by
  simp only [boundaryEnergyIntegrand, energyBoundaryRoot_upper f w hw, exteriorEnergyIntegrand]

lemma boundaryEnergyIntegrand_analytic_upper (f : Flux) (x : ℝ) (hx : x ∈ band)
    (w : ℂ) (hw : 0 < w.im) : AnalyticAt ℂ (boundaryEnergyIntegrand f x) w := by
  apply (exteriorEnergyIntegrand_analytic f x hx w hw).congr
  filter_upwards [Complex.continuous_im.continuousAt.eventually_const_lt hw] with z hz
  exact (boundaryEnergyIntegrand_upper f x z hz).symm

lemma real_energy_interior_regular (f : Flux) (E : ℝ)
    (hE : |(P f).eval E/4| < 1) : (P f).derivative.eval E ≠ 0 := by
  apply ((prop1_simple_roots f ((P f).eval E/4) (abs_lt.mp hE)).2 E ?_).2
  apply (mem_levelRoots_iff f _ E).mpr
  ring

lemma realSign_sq_of_ne_zero (a : ℝ) (ha : a ≠ 0) : (realSign a)^2 = 1 := by
  rcases ha.lt_or_gt with hn | hp
  · simp [realSign, hn, not_lt.mpr hn.le]
  · simp [realSign, hp]

lemma energyBoundaryRoot_sq (f : Flux) (w : ℂ) (hw : 0 ≤ w.im) :
    (energyBoundaryRoot f w)^2 = (energyLevel f w)^2-1 := by
  by_cases h : w.im = 0 ∧ |(P f).eval w.re/4| < 1
  · have he : (w.re:ℂ) = w := by apply Complex.ext <;> simp [h.1]
    have hd := real_energy_interior_regular f w.re h.2
    have hsqrt : ((Real.sqrt (1-((P f).eval w.re/4)^2):ℂ))^2 =
        ((1-((P f).eval w.re/4)^2:ℝ):ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith [abs_lt.mp h.2])]
    have hsign : ((realSign ((P f).derivative.eval w.re):ℂ))^2 = 1 := by
      rw [← Complex.ofReal_pow, realSign_sq_of_ne_zero _ hd, Complex.ofReal_one]
    rw [energyBoundaryRoot, if_pos h, mul_pow, mul_pow, Complex.I_sq, hsign, hsqrt,
      ← he, energyLevel_real]
    simp only [Complex.ofReal_re]
    push_cast
    ring
  · rw [energyBoundaryRoot, if_neg h]
    apply bandRoot_sq
    intro hz
    by_cases hi : w.im = 0
    · apply h
      refine ⟨hi, ?_⟩
      have he : (w.re:ℂ) = w := by apply Complex.ext <;> simp [hi]
      have hh := congrArg Complex.re hz
      rw [← he, energyLevel_real, Complex.ofReal_re, Complex.zero_re] at hh
      rw [hh]
      norm_num
    · exact exteriorComplex_ne_zero _
        (upper_energyLevel_exterior f w (lt_of_le_of_ne hw (Ne.symm hi))) hz

end HarperSquare.ProveEdges
