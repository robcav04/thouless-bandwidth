import HarperSquare.TransferSteps.CompactRemainder
import HarperSquare.TransferSteps.StrictMeans
import HarperSquare.TransferSteps.WeightedCircle
import HarperSquare.TransferSteps.JointMass
import HarperSquare.TransferSteps.HalfAngle
import HarperSquare.LayerSteps.QuadraticRemainder
import HarperSquare.EdgeSteps.HalfTouch
import HarperSquare.PreprintResults
import HarperSquare.PreprintSquareCurve
import HarperSquare.ProveExamples.Elementary
import HarperSquare.ProveExamples.OneSite
import HarperSquare.ProveExamples.Third
import HarperSquare.ProveExamples.Reflection
import Mathlib.Analysis.Calculus.Deriv.Star
import HarperSquare.ProveExamples.FifthJet
import HarperSquare.WalkSteps.OneSiteTime
import HarperSquare.PoissonSteps.ElapsedMeasure

/-! Worked examples of the preprint. Example 3.3 includes both resolved elapsed-time charts. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.Preprint

def oneSiteCircleU (x α : ℝ) : ℂ := (x*Real.sin α:ℝ)+Complex.I*delta x α
def oneSiteCircleW (x α : ℝ) : ℂ := -Complex.I*(x*Real.sin α:ℝ)/(1+delta x α)
def oneSiteCircleZ (α : ℝ) : OnePoint ℝ :=
  if Real.cos (α/2) = 0 then OnePoint.infty else (Real.tan (α/2):ℝ)
def oneSiteDiskRadius (x : ℝ) : ℝ := |x|/(1+Real.sqrt (1-x^2))

/-- Example 3.3: the actual swapped free-square circle and its entire disk image. -/
theorem one_site_circle (x : ℝ) (hx : |x| < 1) :
    (∀ α : ℝ, ‖oneSiteCircleU x α‖ = 1 ∧ 0 < (oneSiteCircleU x α).im ∧
      hop (oneSiteCircleU x α) = (2*x*Real.sin α:ℝ) ∧
      layerMultiplier (oneSiteCircleU x α) = oneSiteCircleW x α ∧
      ‖oneSiteCircleW x α‖ < 1 ∧
      2*(oneSiteCircleW x α).im/(1+‖oneSiteCircleW x α‖^2) = -x*Real.sin α ∧
      (1-‖oneSiteCircleW x α‖^2)/(1+‖oneSiteCircleW x α‖^2) = delta x α) ∧
    Set.range (oneSiteCircleW x) =
      {w : ℂ | w.re = 0 ∧ |w.im| ≤ oneSiteDiskRadius x} ∧
    oneSiteCircleZ 0 = (0:ℝ) ∧ oneSiteCircleZ Real.pi = OnePoint.infty ∧
    (∀ α : ℝ, Real.sin α ≠ 0 →
      hop (oneSiteCircleU x α)*hop (Real.tan (α/2):ℝ) = (4*x:ℂ)) := by
  -- Example 3.3: swap the free-square coordinates and apply the Cayley map.
  -- The endpoint values at sin α=±1, continuity, and the radical bound
  -- give the entire compact imaginary segment (including x=0).
  have hd (α : ℝ) := ExampleProofs.delta_positive x hx α
  have hsq (α : ℝ) : delta x α^2=1-(x*Real.sin α)^2 := by
    have hh := Real.sq_sqrt (Real.sqrt_pos.mp (hd α)).le
    dsimp [delta] at hh ⊢
    nlinarith
  have hdata (α : ℝ) := ProveExamples.upper_circle_data (x*Real.sin α) (delta x α) (hd α) (hsq α)
  simp only [Complex.ofReal_add, Complex.ofReal_one] at hdata
  have hwr (α : ℝ) : (oneSiteCircleW x α).re = 0 := (hdata α).2.2.2.2.1
  have hwi (α : ℝ) : (oneSiteCircleW x α).im = -x*Real.sin α/(1+delta x α) := by
    simpa only [oneSiteCircleW,neg_mul] using (hdata α).2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α
    obtain ⟨hu, him, hhop, hmult, -, -, hw, h1, h2⟩ := hdata α
    refine ⟨hu, him, ?_, hmult, hw, ?_, h2⟩
    · simpa only [oneSiteCircleU,mul_assoc] using hhop
    · simpa only [oneSiteCircleW,neg_mul] using h1
  · apply Set.Subset.antisymm
    · rintro w ⟨α,rfl⟩
      refine ⟨hwr α, ?_⟩
      have hs : Real.sin α^2 ≤ 1 := by
        nlinarith [Real.sin_sq_add_cos_sq α, sq_nonneg (Real.cos α)]
      have hdelta : Real.sqrt (1-x^2) ≤ delta x α := by
        apply Real.sqrt_le_sqrt
        nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg x)]
      rw [hwi, abs_div, abs_mul, abs_neg, abs_of_pos (by linarith [hd α] : 0 < 1+delta x α)]
      dsimp [oneSiteDiskRadius]
      calc
        _ ≤ |x|/(1+delta x α) := by
          exact div_le_div_of_nonneg_right
            (mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one α))
            (by linarith [hd α])
        _ ≤ _ := by gcongr
    · rintro w ⟨hwr', hbound⟩
      have hc : Continuous (fun α => (oneSiteCircleW x α).im) := by
        apply Complex.continuous_im.comp
        unfold oneSiteCircleW delta
        apply Continuous.div (by fun_prop) (by fun_prop)
        intro α
        have hh : (1+delta x α:ℝ) ≠ 0 := by linarith [hd α]
        exact_mod_cast hh
      have hp : (oneSiteCircleW x (Real.pi/2)).im = -x/(1+Real.sqrt (1-x^2)) := by
        simp [hwi, delta]
      have hm : (oneSiteCircleW x (-Real.pi/2)).im = x/(1+Real.sqrt (1-x^2)) := by
        rw [show -Real.pi/2 = -(Real.pi/2) by ring]
        simp [hwi, delta]
      have hrange : w.im ∈ Set.range (fun α => (oneSiteCircleW x α).im) := by
        rcases le_total 0 x with hpos | hneg
        · apply intermediate_value_univ (Real.pi/2) (-Real.pi/2) hc
          rw [hp, hm]
          simpa [oneSiteDiskRadius, abs_of_nonneg hpos, neg_div] using abs_le.mp hbound
        · apply intermediate_value_univ (-Real.pi/2) (Real.pi/2) hc
          rw [hp, hm]
          simpa [oneSiteDiskRadius, abs_of_nonpos hneg, neg_div] using abs_le.mp hbound
      obtain ⟨α, hα⟩ := hrange
      refine ⟨α, Complex.ext ((hwr α).trans hwr'.symm) hα⟩
  · simp [oneSiteCircleZ]
  · simp [oneSiteCircleZ]
  · intro α hsin
    have hs : Real.sin (α/2) ≠ 0 := by
      intro hh
      apply hsin
      rw [show α=2*(α/2) by ring, Real.sin_two_mul, hh]
      ring
    have hc : Real.cos (α/2) ≠ 0 := by
      intro hh
      apply hsin
      rw [show α=2*(α/2) by ring, Real.sin_two_mul, hh]
      ring
    have hhop : hop (Real.tan (α/2):ℝ) = (2/Real.sin α:ℝ) := by
      have hdouble : Real.sin α=2*Real.sin (α/2)*Real.cos (α/2) := by
        simpa only [show 2*(α/2)=α by ring] using Real.sin_two_mul (α/2)
      have ht : Real.tan (α/2)+(Real.tan (α/2))⁻¹=2/Real.sin α := by
        rw [Real.tan_eq_sin_div_cos,inv_div,hdouble]
        field_simp [hs,hc]
        nlinarith [Real.sin_sq_add_cos_sq (α/2)]
      simpa only [hop,Complex.ofReal_add,Complex.ofReal_inv] using
        congrArg (fun t : ℝ => (t:ℂ)) ht
    change hop ((x*Real.sin α:ℝ)+Complex.I*delta x α)*hop (Real.tan (α/2):ℝ) = _
    rw [(hdata α).2.2.1, hhop]
    simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
    field_simp [Complex.ofReal_ne_zero.mpr hsin]
    <;> linear_combination 4*(x:ℂ)*(mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hsin))

/-- Example 3.3: the swapped circle has the printed Hamiltonian elapsed time,
including the two one-channel states in their resolved quartic charts. -/
theorem one_site_elapsed_time (x : ℝ) (hx : |x|<1) :
    (∀ α : ℝ, HasDerivAt (oneSiteTime x) (delta x α)⁻¹ α) ∧
    (∀ α : ℝ, Real.cos (α/2)≠0 ∨ Real.cos ((Real.pi-α)/2)≠0) ∧
    (∀ α : ℝ, Real.cos (α/2)≠0 →
      (WalkSteps.swappedPatch x α).2^2 = squareQuartic x (WalkSteps.swappedPatch x α).1 ∧
      (2*(x:ℂ)*(WalkSteps.swappedPatch x α).1+Complex.I*(WalkSteps.swappedPatch x α).2)/
        (1+(WalkSteps.swappedPatch x α).1^2)=oneSiteCircleU x α) ∧
    (∀ τ : ℝ, Real.cos (oneSiteAngle x τ/2)≠0 →
      HasDerivAt (fun v => WalkSteps.swappedPatch x (oneSiteAngle x v))
        (squareVelocity x true (WalkSteps.swappedPatch x (oneSiteAngle x τ))) τ) ∧
    (∀ τ : ℝ, Real.cos ((Real.pi-oneSiteAngle x τ)/2)≠0 →
      HasDerivAt (fun v => WalkSteps.swappedPatch x (Real.pi-oneSiteAngle x v))
        (squareVelocity x false (WalkSteps.swappedPatch x (Real.pi-oneSiteAngle x τ))) τ) ∧
    (∀ α : ℝ, Real.sin α≠0 →
      HasDerivAt (fun β => (oneSiteCircleU x β,(Real.tan (β/2):ℂ)))
        ((delta x α:ℂ)⁻¹ • flowVelocity ProveWalk.freeFlux
          (oneSiteCircleU x α,(Real.tan (α/2):ℂ))) α) := by
  -- Example 3.3: differentiate the explicit swapped coordinates. The regular
  -- quartic velocities implement (3.4); alpha' = v_x(alpha) gives dτ=dα/v_x.
  refine ⟨fun α => WalkSteps.one_site_time_derivative x α hx,
    WalkSteps.swapped_charts_cover, ?_,
    fun τ hc => WalkSteps.swapped_hamiltonian_flow x τ hx hc,
    fun τ hc => WalkSteps.swapped_reciprocal_flow x τ hx hc,
    fun α hα => WalkSteps.swapped_torus_hamiltonian x α hx hα⟩
  intro α hc
  exact ⟨WalkSteps.swapped_patch_level x α hx hc,
    WalkSteps.swapped_patch_recover x α hc⟩

/-- Example 3.3: pointwise Poisson-kernel algebra and its angular integral. -/
theorem one_site_poisson (x k : ℝ) (hx : |x| < 1) :
    (∀ α : ℝ,
      ((1-‖oneSiteCircleW x α‖^2)/‖phase (-k)-oneSiteCircleW x α‖^2)/delta x α =
        (1-x*Real.sin k*Real.sin α)⁻¹) ∧
    (2*Real.pi)⁻¹*(∫ α in (0:ℝ)..2*Real.pi,
      ((1-‖oneSiteCircleW x α‖^2)/‖phase (-k)-oneSiteCircleW x α‖^2)/delta x α) =
        (delta x k)⁻¹ ∧
    (∫ α in (0:ℝ)..2*Real.pi, (delta x α)⁻¹) = 4*K x := by
  -- Example 3.3: the two Cayley identities cancel the elapsed-time factor
  -- in the boundary Poisson kernel. Integrate by the half-angle formula;
  -- the full elapsed time is the four-quadrant elliptic integral.
  have hy (α : ℝ) : |x*Real.sin α| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one α)).trans_lt hx
  have hpoint (α : ℝ) :
      ((1-‖oneSiteCircleW x α‖^2)/‖phase (-k)-oneSiteCircleW x α‖^2)/delta x α =
        (1-x*Real.sin k*Real.sin α)⁻¹ := by
    let y := x*Real.sin α
    let d := delta x α
    let w := oneSiteCircleW x α
    have hd : 0 < d := ExampleProofs.delta_positive x hx α
    have hd1 : 0 < 1+d := by linarith
    have hs : d^2=1-y^2 := by
      have hh := Real.sq_sqrt (Real.sqrt_pos.mp hd).le
      dsimp [d, y, delta] at hh ⊢
      nlinarith
    obtain ⟨-, -, -, -, hwr, hwi, -, -, -⟩ :=
      ProveExamples.upper_circle_data y d hd hs
    simp only [Complex.ofReal_add,Complex.ofReal_one] at hwr hwi
    change w.re=0 at hwr
    change w.im = -y/(1+d) at hwi
    have hwn : ‖w‖^2=(y/(1+d))^2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq, hwr, hwi]
      ring
    have hpn : ‖phase (-k)-w‖^2 = Real.cos k^2+(-Real.sin k+y/(1+d))^2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq, LayerProofs.phase_real_imag, hwr, hwi,
        Complex.cos_ofReal_re,Complex.sin_ofReal_re]
      ring
    have hden : Real.cos k^2+(-Real.sin k+y/(1+d))^2 =
        2/(1+d)*(1-y*Real.sin k) := by
      field_simp
      linear_combination (1+d)^2*(Real.sin_sq_add_cos_sq k)+hs
    have hnum : 1-(y/(1+d))^2 = 2*d/(1+d) := by
      field_simp
      linear_combination -hs
    have hpos : 0 < 1-y*Real.sin k :=
      kernel_denominator_pos y (Real.sin k) (hy α) (Real.abs_sin_le_one k)
    change ((1-‖w‖^2)/‖phase (-k)-w‖^2)/d = _
    rw [hwn, hpn, hden, hnum]
    rw [show x*Real.sin k*Real.sin α = y*Real.sin k by dsimp [y]; ring]
    field_simp [hd.ne', hd1.ne', hpos.ne']
  refine ⟨hpoint, ?_, (ExampleProofs.elliptic_quadrants x hx).2⟩
  simp_rw [hpoint]
  rw [ProveExamples.sine_integral (x*Real.sin k) (hy k)]
  have he : Real.sqrt (1-(x*Real.sin k)^2)=delta x k := by
    unfold delta
    congr 1
    ring
  rw [he]
  field_simp [Real.pi_ne_zero]

/-- Example 3.3: the disk Poisson formula with actual Hamiltonian elapsed time. -/
theorem one_site_elapsed_poisson (x k : ℝ) (hx : |x|<1) :
    (∀ α : ℝ,
      ((1-‖oneSiteCircleW x α‖^2)/‖phase (-k)-oneSiteCircleW x α‖^2)*
        deriv (oneSiteTime x) α = (1-x*Real.sin k*Real.sin α)⁻¹) ∧
    (2*Real.pi)⁻¹*(∫ α in (0:ℝ)..2*Real.pi,
      ((1-‖oneSiteCircleW x α‖^2)/‖phase (-k)-oneSiteCircleW x α‖^2)*
        deriv (oneSiteTime x) α) = (delta x k)⁻¹ := by
  have ht := (one_site_elapsed_time x hx).1
  have hp := one_site_poisson x k hx
  have he (α : ℝ) : deriv (oneSiteTime x) α=(delta x α)⁻¹ := (ht α).deriv
  simp_rw [he,← div_eq_mul_inv]
  exact ⟨hp.1,hp.2.1⟩

/-- Example 3.3: the O(x³) jet, uniformly in the incident angle. -/
theorem one_site_disk_jet : ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧
    ∀ x α : ℝ, |x| < ε →
      ‖oneSiteCircleW x α+Complex.I/2*(x*Real.sin α:ℝ)‖ ≤ A*|x|^3 := by
  -- Example 3.3: rationalize 1 - v_x(α), using v_x(α)^2 = 1-x²sin²α.
  -- This gives the stated cubic remainder uniformly since |sin α| ≤ 1.
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro x α hx
  have hd := ExampleProofs.delta_positive x hx α
  have hsq : delta x α ^ 2 = 1-x^2*Real.sin α^2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp hd).le
  have he : oneSiteCircleW x α+Complex.I/2*(x*Real.sin α:ℝ) =
      -Complex.I*((x*Real.sin α)^3:ℝ)/(2*(1+delta x α)^2:ℝ) := by
    unfold oneSiteCircleW
    have hd0 : (1+delta x α : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (show 0 < 1+delta x α by linarith))
    have hc : (delta x α:ℂ)^2 = 1-(x:ℂ)^2*(Real.sin α:ℂ)^2 := by
      exact_mod_cast hsq
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    field_simp [hd0]
    linear_combination (x:ℂ)*(Real.sin α:ℂ)*hc
  rw [he, norm_div, norm_mul]
  simp only [norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_pow, abs_mul, abs_of_pos (show 0 < (2:ℝ) by norm_num),
    abs_of_pos (show 0 < 1+delta x α by linarith)]
  have hsin : |Real.sin α| ≤ 1 := Real.abs_sin_le_one α
  have hnum : (|x| * |Real.sin α|)^3 ≤ |x|^3 := by
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg x) hsin
  have hden : 1 ≤ 2*(1+delta x α)^2 := by nlinarith
  simpa only [one_mul] using
    (div_le_self (by positivity : 0 ≤ (|x| * |Real.sin α|)^3) hden).trans hnum

def halfJoint (x k k' : ℝ) : ℝ := (1+x/2*(Real.cos k+Real.cos k'))⁻¹
def halfPlus (x α : ℝ) : ℝ := 1+x*Real.cos (α/2)^2
def halfMinus (x α : ℝ) : ℝ := 1-x*Real.sin (α/2)^2
def halfCircleA (x α : ℝ) : ℝ := Real.sqrt (halfMinus x α/halfPlus x α)
def halfCircleW (x α : ℝ) : ℝ := (halfCircleA x α-1)/(halfCircleA x α+1)

/-- Proposition 4.2: the specified pushforward of R(k',4x) dk'/(2π). -/
def halfDiskLaw (x : ℝ) : Measure ℂ :=
  TransferSteps.weightedCircle (fun α => R halfFlux α (4*x))
    (fun α => (halfCircleW x α:ℂ))
def halfCircleZ (x α : ℝ) : ℂ :=
  (-Real.sin (α/2)*Real.sqrt (halfPlus x α):ℝ)+
    Complex.I*(Real.cos (α/2)*Real.sqrt (halfMinus x α):ℝ)

private theorem half_factors (x α : ℝ) (hx : |x| < 1) :
    0 < halfPlus x α ∧ 0 < halfMinus x α ∧
    halfPlus x α*halfMinus x α = 1+x*Real.cos α-x^2*Real.sin α^2/4 := by
  -- Proposition 4.2: positivity and the half-angle factorization b₊b₋.
  have hbound (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : |x*t| < 1 := by
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_of_le_one_right (abs_nonneg x) ht1).trans_lt hx
  have hs := Real.sin_sq_add_cos_sq (α/2)
  have hc := abs_lt.mp (hbound (Real.cos (α/2)^2) (sq_nonneg _) (by nlinarith [sq_nonneg (Real.sin (α/2))]))
  have hm := abs_lt.mp (hbound (Real.sin (α/2)^2) (sq_nonneg _) (by nlinarith [sq_nonneg (Real.cos (α/2))]))
  have hcos : Real.cos α = Real.cos (α/2)^2-Real.sin (α/2)^2 := by
    have hh := Real.cos_two_mul (α/2)
    rw [show 2*(α/2)=α by ring] at hh
    nlinarith
  have hsin : Real.sin α = 2*Real.sin (α/2)*Real.cos (α/2) := by
    simpa only [show 2*(α/2)=α by ring] using Real.sin_two_mul (α/2)
  refine ⟨by dsimp [halfPlus]; linarith, by dsimp [halfMinus]; linarith, ?_⟩
  dsimp [halfPlus, halfMinus]
  rw [hcos, hsin]
  ring

private theorem half_circle_clock (x α : ℝ) (hx : |x| < 1) :
    R halfFlux α (4*x) = (Real.sqrt (halfPlus x α*halfMinus x α))⁻¹ ∧
    halfCircleA x α*R halfFlux α (4*x) = (halfPlus x α)⁻¹ ∧
    (halfCircleA x α)⁻¹*R halfFlux α (4*x) = (halfMinus x α)⁻¹ := by
  -- Proposition 4.2: R=(b₊b₋)^(-1/2), AR=1/b₊, R/A=1/b₋.
  obtain ⟨hp, hm, he⟩ := half_factors x α hx
  have hR : R halfFlux α (4*x) = (Real.sqrt (halfPlus x α*halfMinus x α))⁻¹ := by
    rw [prop5a α x (abs_lt.mp hx), halfClock, he]
  have hsp := Real.sqrt_pos.mpr hp
  have hsm := Real.sqrt_pos.mpr hm
  refine ⟨hR, ?_, ?_⟩ <;>
    rw [hR, halfCircleA, Real.sqrt_div hm.le, Real.sqrt_mul hp.le] <;>
    field_simp [hsp.ne', hsm.ne'] <;>
    nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt hm.le]

/-- Proposition 4.2: the exact joint law, both marginals and conditional kernel. -/
theorem half_joint_law (x : ℝ) (hx : |x| < 1) :
    (∀ k k', 0 < halfJoint x k k' ∧ halfJoint x k k' = halfJoint x k' k) ∧
    (∀ k, (2*Real.pi)⁻¹*(∫ k' in (0:ℝ)..2*Real.pi, halfJoint x k k') =
      R halfFlux k (4*x)) ∧
    (2*Real.pi)⁻¹*(∫ k in (0:ℝ)..2*Real.pi,
      (2*Real.pi)⁻¹*(∫ k' in (0:ℝ)..2*Real.pi, halfJoint x k k')) = M x ∧
    (∀ k α, R halfFlux α (4*x) = (Real.sqrt (halfPlus x α*halfMinus x α))⁻¹ ∧
      halfJoint x k α/R halfFlux α (4*x) =
        halfCircleA x α/(Real.cos (k/2)^2+halfCircleA x α^2*Real.sin (k/2)^2) ∧
      halfCircleA x α/(Real.cos (k/2)^2+halfCircleA x α^2*Real.sin (k/2)^2) =
        (1-halfCircleW x α^2)/(1-2*halfCircleW x α*Real.cos k+halfCircleW x α^2)) := by
  -- Proposition 4.2: half-angle integration gives the marginal. The
  -- geometric resolvent coefficients are the free-square closed-walk
  -- counts, whose elliptic return series gives M. Finally divide by
  -- the marginal and use A=(1+w)/(1-w) for the conditional Poisson law.
  have hpos (k k' : ℝ) : 0 < 1+x/2*(Real.cos k+Real.cos k') := by
    have hcos : |(Real.cos k+Real.cos k')/2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Real.neg_one_le_cos k, Real.cos_le_one k,
        Real.neg_one_le_cos k', Real.cos_le_one k']
    have hb : |x/2*(Real.cos k+Real.cos k')| < 1 := by
      rw [show x/2*(Real.cos k+Real.cos k') = x*((Real.cos k+Real.cos k')/2) by ring, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg x) hcos).trans_lt hx
    linarith [(abs_lt.mp hb).1]
  have hmarg (k : ℝ) : (2*Real.pi)⁻¹*(∫ k' in (0:ℝ)..2*Real.pi, halfJoint x k k') =
      R halfFlux k (4*x) := by
    have ha : |x/2| < 1+x/2*Real.cos k := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hh : |x*Real.cos k| ≤ |x| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_cos_le_one k)
      linarith [(neg_abs_le (x*Real.cos k)), hx]
    have he (k' : ℝ) : halfJoint x k k' = ((1+x/2*Real.cos k)+(x/2)*Real.cos k')⁻¹ := by
      unfold halfJoint
      congr 1
      ring
    simp_rw [he]
    rw [TransferSteps.half_angle_integral _ _ ha, prop5a k x (abs_lt.mp hx)]
    have hrad : (1+x/2*Real.cos k)^2-(x/2)^2 =
        1+x*Real.cos k-x^2*Real.sin k^2/4 := by
      linear_combination (x^2/4)*(Real.sin_sq_add_cos_sq k)
    rw [hrad, halfClock]
    field_simp [Real.pi_ne_zero]
  refine ⟨?_, hmarg, ?_, ?_⟩
  · intro k k'
    refine ⟨inv_pos.mpr (hpos k k'), ?_⟩
    simp [halfJoint, add_comm]
  · exact TransferSteps.joint_mass x hx
  · intro k α
    obtain ⟨hp, hm, hprod⟩ := half_factors x α hx
    have hR := (half_circle_clock x α hx).1
    have hA : 0 < halfCircleA x α := Real.sqrt_pos.mpr (div_pos hm hp)
    have hsp := Real.sqrt_pos.mpr hp
    have hsm := Real.sqrt_pos.mpr hm
    have hcos (t : ℝ) : Real.cos t = 2*Real.cos (t/2)^2-1 := by
      simpa only [show 2*(t/2)=t by ring] using Real.cos_two_mul (t/2)
    have hden : 1+x/2*(Real.cos k+Real.cos α) =
        halfPlus x α*Real.cos (k/2)^2+halfMinus x α*Real.sin (k/2)^2 := by
      dsimp [halfPlus, halfMinus]
      rw [hcos k, hcos α]
      linear_combination x*(1-Real.cos (k/2)^2)*(Real.sin_sq_add_cos_sq (α/2))
        -(1-x*Real.sin (α/2)^2)*(Real.sin_sq_add_cos_sq (k/2))
    refine ⟨hR, ?_, ?_⟩
    · rw [halfJoint, hden, hR, halfCircleA, Real.sqrt_div hm.le, Real.sqrt_mul hp.le]
      have hd := hpos k α
      rw [hden] at hd
      field_simp [hsp.ne', hsm.ne', hd.ne']
      rw [Real.sq_sqrt hp.le,Real.sq_sqrt hm.le]
      field_simp [hd.ne'] <;> ring
    · let a := halfCircleA x α
      let w := halfCircleW x α
      have hphase : ‖phase k‖=1 := by simp [phase]
      have hn : ‖phase k-(w:ℂ)‖^2=1+w^2-2*w*Real.cos k := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
        simp [Complex.normSq_eq_norm_sq, hphase, Complex.mul_re, phase,
          Complex.exp_mul_I, Complex.cos_ofReal_re]
        ring
      change ExampleProofs.poissonKernelGain (halfCircleA x α) k = _
      rw [← ExampleProofs.gain_kernel _ _ hA]
      unfold poissonKernel
      simp only [sub_zero]
      change (‖phase k‖^2-‖(w:ℂ)‖^2)/‖phase k-(w:ℂ)‖^2 = _
      simp only [sub_zero, hphase, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hn]
      congr 1
      ring

/-- Proposition 4.2, all three stopped means in the k'-coordinate used in print. -/
theorem half_joint_stops (x : ℝ) (hx : |x| < 1) :
    (2*Real.pi)⁻¹*(∫ α in (0:ℝ)..2*Real.pi,
      halfCircleA x α*R halfFlux α (4*x)) = (Real.sqrt (1+x))⁻¹ ∧
    (2*Real.pi)⁻¹*(∫ α in (0:ℝ)..2*Real.pi,
      (halfCircleA x α)⁻¹*R halfFlux α (4*x)) = (Real.sqrt (1-x))⁻¹ ∧
    (∫ α in (0:ℝ)..4*Real.pi, R halfFlux α (4*x)/2) = 4*K x := by
  -- Proposition 4.2, proof: AR=1/b₊ and R/A=1/b₋; the half-angle
  -- substitution integrates these reciprocal quadratics. For elapsed time,
  -- tan(k'/2)=√(1+x)tan ψ gives dτ=dψ/v_x(ψ), over two turns.
  have hcos (α : ℝ) : Real.cos α = 2*Real.cos (α/2)^2-1 := by
    simpa only [show 2*(α/2)=α by ring] using Real.cos_two_mul (α/2)
  have hplus (α : ℝ) : halfPlus x α = (1+x/2)+(x/2)*Real.cos α := by
    dsimp [halfPlus]
    rw [hcos α]
    ring
  have hminus (α : ℝ) : halfMinus x α = (1-x/2)+(x/2)*Real.cos α := by
    dsimp [halfMinus]
    rw [hcos α]
    linear_combination -x*(Real.sin_sq_add_cos_sq (α/2))
  have hpx : |x/2| < 1+x/2 := by rw [abs_div]; norm_num; linarith [abs_lt.mp hx |>.1, le_abs_self x, neg_le_abs x]
  have hmx : |x/2| < 1-x/2 := by rw [abs_div]; norm_num; linarith [abs_lt.mp hx |>.2, le_abs_self x, neg_le_abs x]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [(half_circle_clock x _ hx).2.1, hplus]
    rw [TransferSteps.half_angle_integral _ _ hpx,
      show (1+x/2)^2-(x/2)^2 = 1+x by ring]
    field_simp
  · simp_rw [(half_circle_clock x _ hx).2.2, hminus]
    rw [TransferSteps.half_angle_integral _ _ hmx,
      show (1-x/2)^2-(x/2)^2 = 1-x by ring]
    field_simp
  · exact prop5b_period x (abs_lt.mp hx)

/-- Proposition 4.2: the explicit k'-pushforward realizes the disk
Poisson formula and all its Fourier moments, with total mass M(x). -/
theorem half_joint_disk_law (x : ℝ) (hx : |x|<1) :
    halfDiskLaw x univ = ENNReal.ofReal (M x) ∧
    (∀ k : ℝ, R halfFlux k (4*x) = ∫ w : ℂ,
      (1-‖w‖^2)/‖phase (-k)-w‖^2 ∂halfDiskLaw x) ∧
    (∀ ℓ : ℤ, B halfFlux ℓ (4*x) =
      ∫ w : ℂ, w^ℓ.natAbs ∂halfDiskLaw x) := by
  -- Proposition 4.2, paragraph 3: push forward R dk'/(2π), divide
  -- the joint law by its marginal, and apply Fubini to gain_harmonic.
  have hR : Continuous (fun α => R halfFlux α (4*x)) := by
    simp_rw [prop5a _ x (abs_lt.mp hx)]
    unfold halfClock
    exact (by fun_prop : Continuous (fun α => Real.sqrt
      (1+x*Real.cos α-x^2*Real.sin α^2/4))).inv₀
        (fun α => (Real.sqrt_pos.mpr (ExampleProofs.clock_positive α x hx)).ne')
  have hR0 (α : ℝ) : 0<R halfFlux α (4*x) := by
    rw [prop5a _ x (abs_lt.mp hx),halfClock]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (ExampleProofs.clock_positive α x hx))
  have hA (α : ℝ) : 0<halfCircleA x α := Real.sqrt_pos.mpr
    (div_pos (half_factors x α hx).2.1 (half_factors x α hx).1)
  have hAc : Continuous (halfCircleA x) := by
    unfold halfCircleA halfMinus halfPlus
    apply Real.continuous_sqrt.comp
    exact (by fun_prop : Continuous (fun α => 1-x*Real.sin (α/2)^2)).div
      (by fun_prop) (fun α => (half_factors x α hx).1.ne')
  have hw : Continuous (fun α => (halfCircleW x α:ℂ)) := by
    apply Complex.continuous_ofReal.comp
    exact (hAc.sub continuous_const).div (hAc.add continuous_const)
      (fun α => (show 0<halfCircleA x α+1 by linarith [hA α]).ne')
  have hiR (H : ℂ → ℝ) (hH : Measurable H) :
      (∫ w, H w ∂halfDiskLaw x) =
        (2*Real.pi)⁻¹*(∫ α in (0:ℝ)..2*Real.pi, R halfFlux α (4*x)*H (halfCircleW x α)) := by
    exact TransferSteps.weightedCircle_integral _ _ hR.measurable hw.measurable
      (fun α => (hR0 α).le) H hH
  have hiC (H : ℂ → ℂ) (hH : Measurable H) :
      (∫ w, H w ∂halfDiskLaw x) =
        (2*Real.pi:ℂ)⁻¹*(∫ α in (0:ℝ)..2*Real.pi, (R halfFlux α (4*x):ℂ)*H (halfCircleW x α)) := by
    have hh := TransferSteps.weightedCircle_integral _ _ hR.measurable hw.measurable
      (fun α => (hR0 α).le) H hH
    simpa only [halfDiskLaw,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,
      Complex.ofReal_ofNat] using! hh
  have hj (k α : ℝ) : halfJoint x k α = R halfFlux α (4*x)*
      ExampleProofs.poissonKernelGain (halfCircleA x α) k := by
    have hh := ((half_joint_law x hx).2.2.2 k α).2.1
    exact (div_eq_iff (hR0 α).ne').mp hh |>.trans (mul_comm _ _)
  have hk (k α : ℝ) : (1-‖(halfCircleW x α:ℂ)‖^2)/
      ‖phase (-k)-(halfCircleW x α:ℂ)‖^2 =
        ExampleProofs.poissonKernelGain (halfCircleA x α) k := by
    have hh := ExampleProofs.gain_kernel (halfCircleA x α) (-k) (hA α)
    have hphase : ‖phase (-k)‖=1 := by simp [phase,Complex.norm_exp]
    simpa [poissonKernel,halfCircleW,hphase,ExampleProofs.poissonKernelGain,
      neg_div,Real.cos_neg,Real.sin_neg] using hh
  have hmean : (2*Real.pi)⁻¹*(∫ α in (0:ℝ)..2*Real.pi, R halfFlux α (4*x))=M x := by
    simpa only [(half_joint_law x hx).2.1] using (half_joint_law x hx).2.2.1
  haveI : IsFiniteMeasure (halfDiskLaw x) :=
    TransferSteps.weightedCircle_finite _ _ (hR.intervalIntegrable _ _)
  refine ⟨?_,?_,?_⟩
  · have hh := hiR (fun _ => 1) measurable_const
    simp only [integral_const,smul_eq_mul,mul_one] at hh
    rw [hmean] at hh
    rw [← hh]
    change (halfDiskLaw x) univ = ENNReal.ofReal (((halfDiskLaw x) univ).toReal)
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  · intro k
    rw [hiR _ (by fun_prop)]
    simp_rw [hk,← hj]
    exact ((half_joint_law x hx).2.1 k).symm
  · intro ℓ
    rw [hiC _ (by fun_prop)]
    have hinner (α : ℝ) : (2*Real.pi:ℂ)⁻¹*(∫ k in (0:ℝ)..2*Real.pi,
        phase (-(ℓ:ℝ)*k)*(halfJoint x k α:ℂ)) =
        (R halfFlux α (4*x):ℂ)*(halfCircleW x α:ℂ)^ℓ.natAbs := by
      simp_rw [hj,Complex.ofReal_mul]
      simp_rw [show ∀ k : ℝ, phase (-(ℓ:ℝ)*k)*
        ((R halfFlux α (4*x):ℂ)*(ExampleProofs.poissonKernelGain (halfCircleA x α) k:ℂ)) =
        (R halfFlux α (4*x):ℂ)*(phase (-(ℓ:ℝ)*k)*
        (ExampleProofs.poissonKernelGain (halfCircleA x α) k:ℂ)) by intro k; ring]
      rw [intervalIntegral.integral_const_mul,mul_left_comm,ExampleProofs.gain_harmonic _ (hA α)]
      rfl
    have hden (p : ℝ × ℝ) : 1+x/2*(Real.cos p.1+Real.cos p.2)≠0 := by
      have hp := (half_joint_law x hx).1 p.1 p.2 |>.1
      intro he
      simp [halfJoint,he] at hp
    have hcont : Continuous (Function.uncurry (fun k α : ℝ =>
        phase (-(ℓ:ℝ)*k)*(halfJoint x k α:ℂ))) := by
      unfold halfJoint phase Function.uncurry
      fun_prop (disch := exact hden _)
    have hswap := ExampleProofs.rectangle_swap _ hcont (2*Real.pi) (by positivity)
    have houter : B halfFlux ℓ (4*x) = (2*Real.pi:ℂ)⁻¹*
        (∫ k in (0:ℝ)..2*Real.pi, (2*Real.pi:ℂ)⁻¹*
          (∫ α in (0:ℝ)..2*Real.pi, phase (-(ℓ:ℝ)*k)*(halfJoint x k α:ℂ))) := by
      unfold B
      congr 1
      apply intervalIntegral.integral_congr
      intro k _
      change phase (-(ℓ:ℝ)*k)*(R halfFlux k (4*x):ℂ) = (2*Real.pi:ℂ)⁻¹*
        (∫ α in (0:ℝ)..2*Real.pi, phase (-(ℓ:ℝ)*k)*(halfJoint x k α:ℂ))
      have hm : (R halfFlux k (4*x):ℂ)=(2*Real.pi:ℂ)⁻¹*
          (∫ α in (0:ℝ)..2*Real.pi, (halfJoint x k α:ℂ)) := by
        have hh := congrArg (fun v : ℝ => (v:ℂ)) ((half_joint_law x hx).2.1 k).symm
        simpa only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_ofNat,
          intervalIntegral.integral_ofReal] using hh
      rw [hm,intervalIntegral.integral_const_mul]
      ring
    rw [houter]
    calc
      _ = (2*Real.pi:ℂ)⁻¹*(∫ α in (0:ℝ)..2*Real.pi, (2*Real.pi:ℂ)⁻¹*
          (∫ k in (0:ℝ)..2*Real.pi, phase (-(ℓ:ℝ)*k)*(halfJoint x k α:ℂ))) := by
        have hh := congrArg (fun z : ℂ => (2*Real.pi:ℂ)⁻¹*((2*Real.pi:ℂ)⁻¹*z)) hswap
        simpa only [intervalIntegral.integral_const_mul] using hh
      _ = _ := by simp_rw [hinner]

/-- Proposition 4.2, x>0 consequences: the explicit A and w have the
printed signs, and their stopped means satisfy all four strict inequalities. -/
theorem half_joint_strict (x : ℝ) (hx0 : 0<x) (hx1 : x<1) :
    (∀ α : ℝ, 0<halfCircleA x α ∧ halfCircleA x α<1 ∧ halfCircleW x α<0) ∧
    g halfFlux x<M x ∧ M x<g halfFlux (-x) ∧
    2*M x<g halfFlux x+g halfFlux (-x) ∧
    (M x)^2<g halfFlux x*g halfFlux (-x) := by
  -- Proposition 4.2, paragraph 3: b₊-b₋=x>0, so 0<A<1 and w<0.
  -- The signed-square and strict Cauchy--Schwarz calculations are
  -- `strict_weighted_means`, applied to this nonconstant A with weight R.
  have hx : |x|<1 := by rwa [abs_of_pos hx0]
  have hA (α : ℝ) : 0<halfCircleA x α ∧ halfCircleA x α<1 ∧ halfCircleW x α<0 := by
    obtain ⟨hp,hm,-⟩ := half_factors x α hx
    have hdiff : halfPlus x α-halfMinus x α=x := by
      dsimp [halfPlus,halfMinus]
      nlinarith [Real.sin_sq_add_cos_sq (α/2)]
    have hpos : 0<halfCircleA x α := Real.sqrt_pos.mpr (div_pos hm hp)
    have hlt : halfCircleA x α<1 := by
      unfold halfCircleA
      have hs := Real.sq_sqrt (div_nonneg hm.le hp.le)
      have hratio : halfMinus x α/halfPlus x α<1 := (div_lt_one hp).mpr (by linarith)
      nlinarith [Real.sqrt_nonneg (halfMinus x α/halfPlus x α)]
    refine ⟨hpos,hlt,?_⟩
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hAc : Continuous (halfCircleA x) := by
    unfold halfCircleA halfMinus halfPlus
    apply Real.continuous_sqrt.comp
    exact (by fun_prop : Continuous (fun α => 1-x*Real.sin (α/2)^2)).div
      (by fun_prop) (fun α => (half_factors x α hx).1.ne')
  have hRc : Continuous (fun α => R halfFlux α (4*x)) := by
    simp_rw [prop5a _ x (abs_lt.mp hx)]
    unfold halfClock
    exact (by fun_prop : Continuous (fun α => Real.sqrt
      (1+x*Real.cos α-x^2*Real.sin α^2/4))).inv₀
        (fun α => (Real.sqrt_pos.mpr (ExampleProofs.clock_positive α x hx)).ne')
  have hR0 (α : ℝ) : 0<R halfFlux α (4*x) := by
    rw [prop5a _ x (abs_lt.mp hx),halfClock]
    exact inv_pos.mpr (Real.sqrt_pos.mpr (ExampleProofs.clock_positive α x hx))
  have hsq0 : halfCircleA x 0^2=1/(1+x) := by
    simp only [halfCircleA,halfMinus,halfPlus,zero_div,Real.sin_zero,Real.cos_zero,
      zero_pow (by decide : (2:ℕ)≠0),one_pow,mul_zero,mul_one,sub_zero]
    exact Real.sq_sqrt (by positivity)
  have hsqpi : halfCircleA x Real.pi^2=1-x := by
    simp only [halfCircleA,halfMinus,halfPlus,Real.sin_pi_div_two,Real.cos_pi_div_two,
      zero_pow (by decide : (2:ℕ)≠0),one_pow,mul_zero,mul_one,add_zero,div_one]
    exact Real.sq_sqrt (by linarith)
  have hvar : halfCircleA x 0≠halfCircleA x Real.pi := by
    intro hh
    have he := congrArg (fun v : ℝ => v^2) hh
    rw [hsq0,hsqpi] at he
    have he' : 1=(1-x)*(1+x) := (div_eq_iff (show 1+x≠0 by linarith)).mp he
    nlinarith [sq_pos_of_pos hx0]
  have hh := TransferSteps.strict_weighted_means (2*Real.pi) ((2*Real.pi)⁻¹)
    (by positivity) (by positivity) (fun α => R halfFlux α (4*x)) (halfCircleA x)
    hRc hAc hR0 (fun α => (hA α).1) (fun α => (hA α).2.1)
    ⟨0,⟨le_rfl,by positivity⟩,Real.pi,⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩,hvar⟩
  have hmean : (2*Real.pi)⁻¹*(∫ α in (0:ℝ)..2*Real.pi, R halfFlux α (4*x))=M x := by
    simpa only [(half_joint_law x hx).2.1] using (half_joint_law x hx).2.2.1
  have hplus : (2*Real.pi)⁻¹*(∫ α in (0:ℝ)..2*Real.pi,
      R halfFlux α (4*x)*halfCircleA x α)=g halfFlux x := by
    rw [prop5a_density _ (by linarith)]
    simpa only [mul_comm,halfHeight] using (half_joint_stops x hx).1
  have hminus : (2*Real.pi)⁻¹*(∫ α in (0:ℝ)..2*Real.pi,
      R halfFlux α (4*x)/halfCircleA x α)=g halfFlux (-x) := by
    rw [prop5a_density _ (by linarith)]
    simpa only [div_eq_mul_inv,mul_comm,halfHeight,sub_eq_add_neg] using (half_joint_stops x hx).2.1
  dsimp only at hh
  rw [hmean,hplus,hminus] at hh
  exact ⟨hA,hh⟩

/-- Proposition 4.3, its explicitly stated low-order asymptotic consequences. -/
theorem half_flux_jets :
    Asymptotics.IsBigO (𝓝 (0:ℝ)) (fun x => B halfFlux 1 (4*x)+(x/4:ℝ))
      (fun x : ℝ => (x:ℂ)^3) ∧
    Asymptotics.IsBigO (𝓝 (0:ℝ)) (fun x => error halfFlux x+x/2-x^2/8)
      (fun x => x^3) := by
  -- Proposition 4.3, last paragraph: extract d=1,2 from the squared
  -- binomial formula. Compact Fourier integration makes the omitted terms O(x³).
  let b : ℝ → ℂ := fun x => B halfFlux 1 (4*x)
  have hbcoeff (d : ℕ) : taylor b d = (4:ℂ)^d*layerTaylor halfFlux 1 d := by
    rw [show b = (fun x => B halfFlux 1 (4*x)) from rfl, taylor_dilate]
    simp [layerTaylor, Complex.real_smul, Complex.ofReal_pow]
  have hb0 : taylor b 0 = 0 := by
    have hh := prop5c 0 1
    norm_num [halfLayerBinomial] at hh
    simpa [hbcoeff] using hh
  have hb1 : taylor b 1 = -1/4 := by
    have hh := prop5c 1 1
    norm_num [halfLayerBinomial] at hh
    rw [hbcoeff]
    norm_num
    linear_combination hh/4
  have hb2 : taylor b 2 = 0 := by
    have hh := prop5c 2 1
    norm_num [halfLayerBinomial] at hh
    rw [hbcoeff,hh]
    simp
  have hbc : ContDiffOn ℝ 3 b (Ioo (-1/4:ℝ) (1/4)) := by
    apply (TransferSteps.layer_contDiff halfFlux 1 3).comp
      (contDiffOn_const.mul contDiffOn_id)
    intro x hx
    change 4*x∈Ioo (-2:ℝ) 2
    constructor <;> linarith [hx.1,hx.2]
  have hrem := TransferSteps.smooth_taylor_remainder b (-1/4) (1/4)
    (by norm_num) (by norm_num) 3 hbc
  have he0 : taylor (error halfFlux) 0 = 0 := by
    simp [taylor, error, prop1_centre, reference_centre_value]
  have he1 : taylor (error halfFlux) 1 = -1/2 := congrArg Prod.fst prop5c_centre
  have he2 : taylor (error halfFlux) 2 = 1/8 := congrArg Prod.snd prop5c_centre
  have hea : AnalyticAt ℝ (error halfFlux) 0 :=
    (density_analytic halfFlux 0 (by constructor <;> norm_num)).sub reference_analytic_centre
  have herem := ProveExamples.taylor_remainder (error halfFlux) hea 3
  constructor
  · have hh : Asymptotics.IsBigO (𝓝 (0:ℝ))
        (fun x => b x+(x/4:ℝ)) (fun x : ℝ => x^3) := by
      convert hrem using 1
      funext x
      simp [Finset.sum_range_succ, hb0, hb1, hb2, Complex.real_smul]
      push_cast
      ring
    apply Asymptotics.IsBigO.of_norm_right
    simpa only [norm_pow, Complex.norm_real] using hh.norm_right
  · convert herem using 1
    funext x
    simp [Finset.sum_range_succ, he0, he1, he2, smul_eq_mul]
    ring

/-- Example 9.3: the continuous mass and exact saturation of the sine bound. -/
theorem half_continuous_mass :
    (densityMeasure halfFoldContinuous univ).toReal = 1-(Real.sqrt 2)⁻¹ ∧
    (fold halfFlux {(-1:ℝ)}).toReal = (Real.sqrt 2)⁻¹ ∧
    fold halfFlux {(1:ℝ)} = 0 ∧
    (spectralLength halfFlux).toReal = 8*Real.sin (Real.pi/4) := by
  -- Example 9.3: the exterior density and the weighted tip limits give
  -- μ₂ = ρ dλ + (1/√2)δ₋₁. Subtract the atom from total mass one.
  have hnull (a : ℝ) : densityMeasure halfFoldContinuous {a} = 0 := by
    simp [densityMeasure]
  have hatom : fold halfFlux {(-1:ℝ)} = ENNReal.ofReal ((Real.sqrt 2)⁻¹) := by
    rw [prop5e_fold]
    simp [hnull]
  have hplus : fold halfFlux {(1:ℝ)} = 0 := by
    rw [prop5e_fold]
    norm_num [hnull,Pi.single_apply]
  have hmass : densityMeasure halfFoldContinuous univ +
      ENNReal.ofReal ((Real.sqrt 2)⁻¹) = 1 := by
    simpa [prop5e_fold] using (prop2 halfFlux).probability
  have hfinite : densityMeasure halfFoldContinuous univ ≠ ⊤ := by
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hmass]; exact le_add_right le_rfl)
  have hr := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_add hfinite ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at hr
  refine ⟨by linarith, ?_, hplus, ?_⟩
  · rw [hatom, ENNReal.toReal_ofReal (by positivity)]
  -- The same example reads the spectral interval [-2√2,2√2] directly.
  · rw [spectralLength, prop5e_spectral_interval, Real.volume_Icc,
      ENNReal.toReal_ofReal (by nlinarith [Real.sqrt_nonneg (2:ℝ)]), Real.sin_pi_div_four]
    ring

/-- Example 9.3: the touching-pair formula at E=0 gives the same mass
1/sqrt(2) as the inner weighted-height calculation. -/
theorem half_touch_mass_value :
    (halfFlux.q:ℝ)/(4*Real.sqrt (|(P halfFlux).derivative.derivative.eval 0/4|)) =
      (Real.sqrt 2)⁻¹ :=
  EdgeSteps.half_touch_value


private theorem half_reflection_norm (x α : ℝ) (hx : |x|<1) :
    ‖halfCircleZ x α‖=1 := by
  -- Example 7.4: the squared real and imaginary parts sum to one.
  obtain ⟨hp,hm,-⟩ := half_factors x α hx
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,halfCircleZ,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,sub_zero,add_zero,zero_add]
  simp only [← pow_two,mul_pow,neg_sq,Real.sq_sqrt hp.le,Real.sq_sqrt hm.le]
  dsimp [halfPlus,halfMinus]
  nlinarith [Real.sin_sq_add_cos_sq (α/2)]

private theorem half_reflection_logs (x α : ℝ) (hx : |x|<1) :
    deriv (fun t => Real.log (halfCircleA t α)) x =
      -1/(2*halfPlus x α*halfMinus x α) ∧
    deriv (fun a => Real.log (halfCircleA x a)) α =
      -x^2*Real.sin α/(4*halfPlus x α*halfMinus x α) := by
  -- Example 7.4: differentiate log A = (log b₋ - log b₊)/2.
  obtain ⟨hp,hm,-⟩ := half_factors x α hx
  have hrepr (t β : ℝ) (ht : |t|<1) :
      Real.log (halfCircleA t β) =
        (Real.log (halfMinus t β)-Real.log (halfPlus t β))/2 := by
    obtain ⟨hpt,hmt,-⟩ := half_factors t β ht
    rw [halfCircleA,Real.log_sqrt (div_nonneg hmt.le hpt.le),Real.log_div hmt.ne' hpt.ne']
  have hxp : HasDerivAt (fun t => halfPlus t α) (Real.cos (α/2)^2) x := by
    simpa [halfPlus] using ((hasDerivAt_id x).mul_const (Real.cos (α/2)^2)).const_add 1
  have hxm : HasDerivAt (fun t => halfMinus t α) (-Real.sin (α/2)^2) x := by
    convert (hasDerivAt_const x (1:ℝ)).sub
      ((hasDerivAt_id x).mul_const (Real.sin (α/2)^2)) using 1 <;>
      (try funext t) <;> simp [halfMinus,Pi.sub_apply]
  have hs : HasDerivAt (fun β : ℝ => Real.sin (β/2)) (Real.cos (α/2)/2) α := by
    convert (Real.hasDerivAt_sin (α/2)).comp α ((hasDerivAt_id α).div_const 2) using 1 <;> (try funext t) <;> (first | rfl | ring)
  have hc : HasDerivAt (fun β : ℝ => Real.cos (β/2)) (-Real.sin (α/2)/2) α := by
    convert (Real.hasDerivAt_cos (α/2)).comp α ((hasDerivAt_id α).div_const 2) using 1 <;> (try funext t) <;> (first | rfl | ring)
  have hap : HasDerivAt (halfPlus x) (-x*Real.sin (α/2)*Real.cos (α/2)) α := by
    convert ((hc.pow 2).const_mul x).const_add 1 using 1 <;> (try funext t) <;> (try dsimp [halfPlus]) <;> ring
  have ham : HasDerivAt (halfMinus x) (-x*Real.sin (α/2)*Real.cos (α/2)) α := by
    convert (hasDerivAt_const α (1:ℝ)).sub ((hs.pow 2).const_mul x) using 1 <;>
      (try funext t) <;> (try dsimp [halfMinus]) <;> ring
  have hex : (fun t => Real.log (halfCircleA t α)) =ᶠ[𝓝 x]
      (fun t => (Real.log (halfMinus t α)-Real.log (halfPlus t α))/2) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hx)] with t ht
    exact hrepr t α (abs_lt.mpr ht)
  have hea : (fun β => Real.log (halfCircleA x β)) =ᶠ[𝓝 α]
      (fun β => (Real.log (halfMinus x β)-Real.log (halfPlus x β))/2) :=
    Filter.Eventually.of_forall (fun β => hrepr x β hx)
  constructor
  · rw [(((hxm.log hm.ne').sub (hxp.log hp.ne')).div_const 2).congr_of_eventuallyEq hex |>.deriv]
    field_simp [hp.ne',hm.ne']
    dsimp [halfPlus,halfMinus]
    linear_combination -(Real.sin_sq_add_cos_sq (α/2))
  · rw [(((ham.log hm.ne').sub (hap.log hp.ne')).div_const 2).congr_of_eventuallyEq hea |>.deriv]
    have hsin : Real.sin α=2*Real.sin (α/2)*Real.cos (α/2) := by
      simpa only [show 2*(α/2)=α by ring] using Real.sin_two_mul (α/2)
    rw [hsin]
    field_simp [hp.ne',hm.ne']
    dsimp [halfPlus,halfMinus]
    linear_combination -4*x^2*Real.sin (α/2)*Real.cos (α/2)*(Real.sin_sq_add_cos_sq (α/2))

private theorem half_reflection_level (x α : ℝ) (hx : |x|<1) :
    D halfFlux (Complex.I*halfCircleA x α) (halfCircleZ x α) = (4*x:ℂ) ∧
    layerMultiplier (Complex.I*halfCircleA x α) = (halfCircleW x α:ℂ) := by
  -- Example 7.4: insert 1-A²=x/b₊ and (A⁻¹-A)²=x²/(b₊b₋)
  -- into the continued quartic, then apply the Cayley map.
  obtain ⟨hp,hm,-⟩ := half_factors x α hx
  let a := halfCircleA x α
  have ha : 0<a := Real.sqrt_pos.mpr (div_pos hm hp)
  have ha2 : a^2=halfMinus x α/halfPlus x α := Real.sq_sqrt (div_pos hm hp).le
  have hdif : halfPlus x α-halfMinus x α=x := by
    dsimp [halfPlus,halfMinus]
    linear_combination x*(Real.sin_sq_add_cos_sq (α/2))
  have h1 : 1-a^2=x/halfPlus x α := by
    rw [ha2]
    field_simp [hp.ne']
    linarith [hdif]
  have h2 : (a⁻¹-a)^2=x^2/(halfPlus x α*halfMinus x α) := by
    rw [show a⁻¹-a=(1-a^2)/a by field_simp [ha.ne'] <;> ring,h1,div_pow,ha2]
    field_simp [hp.ne',hm.ne']
  have hi : (halfCircleZ x α).im^2=Real.cos (α/2)^2*halfMinus x α := by
    simp only [halfCircleZ,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add,
      mul_pow,Real.sq_sqrt hm.le]
  constructor
  · rw [ProveExamples.half_trace_unit a ha _ (half_reflection_norm x α hx)]
    have he : 4*(1-a^2+(a⁻¹-a)^2*(halfCircleZ x α).im^2)=4*x := by
      rw [h1,h2,hi]
      field_simp [hp.ne',hm.ne'] <;> simp [halfPlus] <;> ring
    exact_mod_cast he
  · change (Complex.I*(a:ℂ)-Complex.I)/(Complex.I*a+Complex.I) = ((a-1)/(a+1):ℝ)
    rw [show Complex.I*(a:ℂ)-Complex.I=Complex.I*(a-1) by ring,
      show Complex.I*(a:ℂ)+Complex.I=Complex.I*(a+1) by ring,
      mul_div_mul_left _ _ Complex.I_ne_zero]
    push_cast
    rfl

private theorem half_reflection_angles (x α : ℝ) (hx : |x|<1) :
    (deriv (halfCircleZ x) α/(Complex.I*halfCircleZ x α)).re =
      (1+x*Real.cos α)/(2*Real.sqrt (halfPlus x α*halfMinus x α)) ∧
    (deriv (fun t => halfCircleZ t α) x/(Complex.I*halfCircleZ x α)).re =
      Real.sin (α/2)*Real.cos (α/2)/(2*Real.sqrt (halfPlus x α*halfMinus x α)) := by
  -- Example 7.4: dθ = Re(z) d Im(z) - Im(z) d Re(z).
  obtain ⟨hp,hm,-⟩ := half_factors x α hx
  let s := Real.sin (α/2)
  let c := Real.cos (α/2)
  let p := Real.sqrt (halfPlus x α)
  let m := Real.sqrt (halfMinus x α)
  have hp0 : 0<p := Real.sqrt_pos.mpr hp
  have hm0 : 0<m := Real.sqrt_pos.mpr hm
  have hp2 : p^2=1+x*c^2 := Real.sq_sqrt hp.le
  have hm2 : m^2=1-x*s^2 := Real.sq_sqrt hm.le
  have hunit : s^2+c^2=1 := Real.sin_sq_add_cos_sq (α/2)
  have hs : HasDerivAt (fun β : ℝ => Real.sin (β/2)) (c/2) α := by
    convert (Real.hasDerivAt_sin (α/2)).comp α ((hasDerivAt_id α).div_const 2) using 1 <;> (try funext t) <;> (first | rfl | ring)
  have hc : HasDerivAt (fun β : ℝ => Real.cos (β/2)) (-s/2) α := by
    convert (Real.hasDerivAt_cos (α/2)).comp α ((hasDerivAt_id α).div_const 2) using 1 <;> (try funext t) <;> (first | rfl | ring)
  have hbp : HasDerivAt (halfPlus x) (-x*s*c) α := by
    convert ((hc.pow 2).const_mul x).const_add 1 using 1 <;> (try funext t) <;> (try dsimp [halfPlus]) <;> ring
  have hbm : HasDerivAt (halfMinus x) (-x*s*c) α := by
    convert (hasDerivAt_const α (1:ℝ)).sub ((hs.pow 2).const_mul x) using 1 <;>
      (try funext t) <;> (try dsimp [halfMinus]) <;> ring
  have hpd := hbp.sqrt hp.ne'
  have hmd := hbm.sqrt hm.ne'
  change HasDerivAt (fun β => Real.sqrt (halfPlus x β)) (-x*s*c/(2*p)) α at hpd
  change HasDerivAt (fun β => Real.sqrt (halfMinus x β)) (-x*s*c/(2*m)) α at hmd
  have hZa : HasDerivAt (halfCircleZ x)
      (((-(c/2)*p-s*(-x*s*c/(2*p)):ℝ):ℂ)+
        Complex.I*((-(s/2)*m+c*(-x*s*c/(2*m)):ℝ):ℂ)) α := by
    convert ((hs.neg.mul hpd).ofReal_comp).add
      (((hc.mul hmd).ofReal_comp).const_mul Complex.I) using 1 <;>
      (try funext t) <;> (try dsimp [halfCircleZ,s,c,p,m]) <;> push_cast <;> ring
  have hxp : HasDerivAt (fun t => halfPlus t α) (c^2) x := by
    simpa [halfPlus,c] using ((hasDerivAt_id x).mul_const (c^2)).const_add 1
  have hxm : HasDerivAt (fun t => halfMinus t α) (-s^2) x := by
    convert (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).mul_const (s^2)) using 1 <;>
      (try funext t) <;> simp [halfMinus,s]
  have hZx : HasDerivAt (fun t => halfCircleZ t α)
      (((-s*(c^2/(2*p)):ℝ):ℂ)+Complex.I*((c*(-s^2/(2*m)):ℝ):ℂ)) x := by
    convert (((hxp.sqrt hp.ne').const_mul (-s)).ofReal_comp).add
      ((((hxm.sqrt hm.ne').const_mul c).ofReal_comp).const_mul Complex.I) using 1 <;>
      (try funext t) <;> (try dsimp [halfCircleZ,s,c,p,m]) <;> push_cast <;> ring
  have hz := half_reflection_norm x α hx
  have hcos : Real.cos α=c^2-s^2 := by
    have hh := Real.cos_two_mul (α/2)
    rw [show 2*(α/2)=α by ring] at hh
    dsimp [c,s] at hunit ⊢
    nlinarith
  have hroot : Real.sqrt (halfPlus x α*halfMinus x α)=p*m := Real.sqrt_mul hp.le _
  constructor
  · rw [hZa.deriv,ProveExamples.angle_differential _ _ hz,hroot,hcos]
    simp only [halfCircleZ,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,one_mul,sub_zero,add_zero,zero_add]
    change (-s*p)*(-(s/2)*m+c*(-x*s*c/(2*m)))-
      (c*m)*(-(c/2)*p-s*(-x*s*c/(2*p)))=(1+x*(c^2-s^2))/(2*(p*m))
    field_simp [hp0.ne',hm0.ne']
    rw [hp2,hm2]
    linear_combination (1+x*(c^2-s^2))*hunit
  · rw [hZx.deriv,ProveExamples.angle_differential _ _ hz,hroot]
    simp only [halfCircleZ,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,one_mul,sub_zero,add_zero,zero_add]
    change (-s*p)*(c*(-s^2/(2*m)))-(c*m)*(-s*(c^2/(2*p)))=s*c/(2*(p*m))
    field_simp [hp0.ne',hm0.ne']
    rw [hp2,hm2]
    linear_combination s*c*hunit

private theorem half_reflection_lift (x : ℝ) (hx : |x|<1) :
    ∃ θ : ℝ → ℝ, (∀ α, phase (θ α)=halfCircleZ x α) ∧
      (∀ α, θ (α+4*Real.pi)=θ α+2*Real.pi) ∧ StrictMono θ := by
  -- Example 7.4: positive square-root factors preserve the four quadrants.
  -- The explicit continuous argument below lifts that single positive winding.
  let p : ℝ → ℝ := fun α => Real.sqrt (halfPlus x α)
  let m : ℝ → ℝ := fun α => Real.sqrt (halfMinus x α)
  have hp (α : ℝ) : 0<p α := Real.sqrt_pos.mpr (half_factors x α hx).1
  have hm (α : ℝ) : 0<m α := Real.sqrt_pos.mpr (half_factors x α hx).2.1
  have hp2 (α : ℝ) : p α^2=1+x*Real.cos (α/2)^2 := Real.sq_sqrt (half_factors x α hx).1.le
  have hm2 (α : ℝ) : m α^2=1-x*Real.sin (α/2)^2 := Real.sq_sqrt (half_factors x α hx).2.1.le
  have hpd (α : ℝ) : HasDerivAt p
      (-x*Real.sin (α/2)*Real.cos (α/2)/(2*p α)) α := by
    have hc := (Real.hasDerivAt_cos (α/2)).comp α ((hasDerivAt_id α).div_const 2)
    have hh := (((hc.pow 2).const_mul x).const_add 1).sqrt (half_factors x α hx).1.ne'
    convert hh using 1 <;> (try funext t) <;> (try dsimp [p,halfPlus]) <;> ring
  have hmd (α : ℝ) : HasDerivAt m
      (-x*Real.sin (α/2)*Real.cos (α/2)/(2*m α)) α := by
    have hs := (Real.hasDerivAt_sin (α/2)).comp α ((hasDerivAt_id α).div_const 2)
    have hh := ((hasDerivAt_const α (1:ℝ)).sub ((hs.pow 2).const_mul x)).sqrt
      (half_factors x α hx).2.1.ne'
    convert hh using 1 <;> (try funext t) <;> (try dsimp [m,halfMinus]) <;> ring
  let b : ℝ → ℝ := fun α => p α/m α
  have hb (α : ℝ) : 0<b α := div_pos (hp α) (hm α)
  let θ : ℝ → ℝ := fun α => Real.pi/2+ExampleProofs.scaledAngle (b α) (α/2)
  have hcs (α : ℝ) : Real.cos (θ α) = -p α*Real.sin (α/2) ∧
      Real.sin (θ α)=m α*Real.cos (α/2) := by
    have hn : Real.cos (α/2)^2*m α^2+Real.sin (α/2)^2*p α^2=1 := by
      rw [hp2,hm2]
      nlinarith [Real.sin_sq_add_cos_sq (α/2)]
    have hroot : Real.sqrt (Real.cos (α/2)^2+b α^2*Real.sin (α/2)^2)=1/m α := by
      have he : Real.cos (α/2)^2+b α^2*Real.sin (α/2)^2=(1/m α)^2 := by
        dsimp [b]
        field_simp [(hm α).ne']
        nlinarith [hn]
      rw [he,Real.sqrt_sq (by positivity)]
    obtain ⟨hc,hs⟩ := ExampleProofs.scaledAngle_sin_cos (b α) (α/2) (hb α)
    dsimp [θ]
    rw [Real.cos_add,Real.sin_add,Real.cos_pi_div_two,Real.sin_pi_div_two]
    simp only [zero_mul,one_mul,zero_sub,zero_add]
    rw [hc,hs,hroot]
    dsimp [b]
    constructor <;> field_simp [(hm α).ne'] <;> ring
  have hpDif : Differentiable ℝ p := fun α => (hpd α).differentiableAt
  have hmDif : Differentiable ℝ m := fun α => (hmd α).differentiableAt
  have hbDif : Differentiable ℝ b := hpDif.div hmDif (fun α => (hm α).ne')
  have hsDif : Differentiable ℝ (fun α : ℝ => Real.sin (α/2)) := by fun_prop
  have hcDif : Differentiable ℝ (fun α : ℝ => Real.cos (α/2)) := by fun_prop
  have hden (α : ℝ) : Real.cos (α/2)^2+b α*Real.sin (α/2)^2 ≠ 0 := by
    have hh := ExampleProofs.trig_form_positive 1 (b α) (α/2) (by norm_num) (hb α)
    simpa using hh.ne'
  have hθ : Differentiable ℝ θ := by
    dsimp [θ,ExampleProofs.scaledAngle]
    apply Differentiable.add (differentiable_const (Real.pi/2))
    apply Differentiable.add (differentiable_id.div_const 2)
    exact Real.differentiable_arctan.comp
      ((((hbDif.sub (differentiable_const (1:ℝ))).mul hsDif).mul hcDif).div
        ((hcDif.pow 2).add (hbDif.mul (hsDif.pow 2))) hden)
  refine ⟨θ,?_,?_,?_⟩
  · intro α
    rw [LayerProofs.phase_real_imag,(hcs α).1,(hcs α).2]
    dsimp [halfCircleZ,p,m]
    push_cast
    ring
  · intro α
    have hbperiod : b (α+4*Real.pi)=b α := by
      dsimp [b,p,m,halfPlus,halfMinus]
      rw [show (α+4*Real.pi)/2=α/2+2*Real.pi by ring]
      simp
    dsimp [θ]
    rw [hbperiod,show (α+4*Real.pi)/2=(α/2+Real.pi)+Real.pi by ring,
      ExampleProofs.scaledAngle_add_pi,ExampleProofs.scaledAngle_add_pi]
    ring
  · exact ExampleProofs.ellipse_phase_increasing x hx m p θ hθ hm hp hm2 hp2 hmd hpd hcs

/-- Example 7.4: the explicit reflection circle, its elapsed-time area
coefficient, and the four derivatives used to compute that coefficient. -/
theorem half_reflection_circle (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) :
    (∀ α : ℝ, ‖halfCircleZ x α‖ = 1 ∧
      D halfFlux (Complex.I*halfCircleA x α) (halfCircleZ x α) = (4*x:ℂ) ∧
      layerMultiplier (Complex.I*halfCircleA x α) = (halfCircleW x α:ℂ) ∧
      (deriv (halfCircleZ x) α/(Complex.I*halfCircleZ x α)).re =
        (1+x*Real.cos α)/(2*Real.sqrt (halfPlus x α*halfMinus x α)) ∧
      (deriv (fun t => halfCircleZ t α) x/(Complex.I*halfCircleZ x α)).re =
        Real.sin (α/2)*Real.cos (α/2)/(2*Real.sqrt (halfPlus x α*halfMinus x α)) ∧
      deriv (fun t => Real.log (halfCircleA t α)) x =
        -1/(2*halfPlus x α*halfMinus x α) ∧
      deriv (fun a => Real.log (halfCircleA x a)) α =
        -x^2*Real.sin α/(4*halfPlus x α*halfMinus x α)) ∧
    (∃ θ : ℝ → ℝ, (∀ α, phase (θ α) = halfCircleZ x α) ∧
      (∀ α, θ (α+4*Real.pi) = θ α+2*Real.pi) ∧ StrictMono θ) ∧
    (∀ α : ℝ, -2*(
      deriv (fun t => Real.log (halfCircleA t α)) x *
        (deriv (halfCircleZ x) α/(Complex.I*halfCircleZ x α)).re -
      deriv (fun a => Real.log (halfCircleA x a)) α *
        (deriv (fun t => halfCircleZ t α) x/(Complex.I*halfCircleZ x α)).re) =
          R halfFlux α (4*x)/2) := by
  -- Example 7.4: the explicit unit orbit and Cayley coordinate, the four
  -- differentiated coordinates, the positive single winding, and finally
  -- the coefficient of -2 d log(A) ∧ dθ, in the order used in print.
  refine ⟨?_,half_reflection_lift x hx.2,?_⟩
  · intro α
    exact ⟨half_reflection_norm x α hx.2,
      (half_reflection_level x α hx.2).1,(half_reflection_level x α hx.2).2,
      (half_reflection_angles x α hx.2).1,(half_reflection_angles x α hx.2).2,
      (half_reflection_logs x α hx.2).1,(half_reflection_logs x α hx.2).2⟩
  · intro α
    obtain ⟨hp,hm,hprod⟩ := half_factors x α hx.2
    have hroot : Real.sqrt (halfPlus x α*halfMinus x α) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hp hm)).ne'
    rw [(half_reflection_logs x α hx.2).1,(half_reflection_logs x α hx.2).2,
      (half_reflection_angles x α hx.2).1,(half_reflection_angles x α hx.2).2,
      (half_circle_clock x α hx.2).1]
    have hsin : Real.sin α=2*Real.sin (α/2)*Real.cos (α/2) := by
      simpa only [show 2*(α/2)=α by ring] using Real.sin_two_mul (α/2)
    rw [hsin] at hprod ⊢
    field_simp [hp.ne',hm.ne',hroot]
    linear_combination -4*hprod

/-- Example 7.4: the explicit pair is the actual complete elapsed-time
orbit. Its elapsed-time measure pushes forward to the single-turn measure
of Proposition 4.2; its two nearest physical lines are at ±Kperp. -/
theorem half_reflection_elapsed_orbit (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) :
    ∃ Γ : CompleteLevelOrbit halfFlux x,
      (∀ α : ℝ,
        Γ.u ((∫ a in (0:ℝ)..α, R halfFlux a (4*x)/2 : ℝ):ℂ)=Complex.I*halfCircleA x α ∧
        Γ.z ((∫ a in (0:ℝ)..α, R halfFlux a (4*x)/2 : ℝ):ℂ)=halfCircleZ x α ∧
        Γ.w ((∫ a in (0:ℝ)..α, R halfFlux a (4*x)/2 : ℝ):ℂ)=(halfCircleW x α:ℂ)) ∧
      (∀ α : ℝ, 0<R halfFlux α (4*x)/2 ∧
        HasDerivAt (fun b => ∫ a in (0:ℝ)..b, R halfFlux a (4*x)/2)
          (R halfFlux α (4*x)/2) α) ∧
      (∀ Φ : ℂ → ℝ, Continuous Φ →
        (2*Real.pi)⁻¹*(∫ v in (0:ℝ)..4*K x, Φ (Γ.w v)) =
          (2*Real.pi)⁻¹*(∫ α in (0:ℝ)..2*Real.pi,
            Φ (halfCircleW x α:ℂ)*R halfFlux α (4*x))) ∧
      0<Kperp x ∧
      (∀ v : ℝ, ‖Γ.w ((v:ℂ)+Complex.I*Kperp x)‖=1) ∧
      (∀ v : ℝ, ‖Γ.w ((v:ℂ)-Complex.I*Kperp x)‖=1) ∧
      ∀ t : ℂ, |t.im|<Kperp x → AnalyticAt ℂ Γ.w t ∧ ‖Γ.w t‖<1 := by
  -- Example 7.4: use the explicit level pair and the four derivatives
  -- already computed above. The area coefficient is dτ/dk′. Choosing
  -- the matching turning point and uniqueness identify the full pair.
  have hAp : ∀ t∈band, ∀ a, 0<halfCircleA t a := by
    intro t ht a
    obtain ⟨hp,hm,-⟩ := half_factors t a (abs_lt.mpr ht)
    exact Real.sqrt_pos.mpr (div_pos hm hp)
  have hAd : ∀ a, DifferentiableAt ℝ (fun t => halfCircleA t a) x ∧
      DifferentiableAt ℝ (halfCircleA x) a := by
    intro a
    obtain ⟨hp,hm,-⟩ := half_factors x a hx.2
    have hp' := hp.ne'
    have hdiv := div_ne_zero hm.ne' hp.ne'
    dsimp [halfCircleA,halfMinus,halfPlus] at hdiv hp' ⊢
    constructor
    · fun_prop (disch := assumption)
    · change DifferentiableAt ℝ (fun b => halfCircleA x b) a
      dsimp only [halfCircleA,halfMinus,halfPlus]
      fun_prop (disch := assumption)
  have hZd : ∀ a, DifferentiableAt ℝ (fun t => halfCircleZ t a) x ∧
      DifferentiableAt ℝ (halfCircleZ x) a := by
    intro a
    obtain ⟨hp,hm,-⟩ := half_factors x a hx.2
    have hp' := hp.ne'
    have hm' := hm.ne'
    dsimp [halfCircleZ,halfMinus,halfPlus] at hp' hm' ⊢
    constructor
    · fun_prop (disch := assumption)
    · change DifferentiableAt ℝ (fun b => halfCircleZ x b) a
      dsimp only [halfCircleZ,halfMinus,halfPlus]
      fun_prop (disch := assumption)
  have hσc : Continuous (fun a => R halfFlux a (4*x)/2) := by
    have he : (fun a => R halfFlux a (4*x)/2)=
        fun a => (Real.sqrt (halfPlus x a*halfMinus x a))⁻¹/2 :=
      funext fun a => by rw [(half_circle_clock x a hx.2).1]
    rw [he]
    apply continuous_iff_continuousAt.mpr
    intro a
    obtain ⟨hp,hm,-⟩ := half_factors x a hx.2
    have hn := (Real.sqrt_pos.mpr (mul_pos hp hm)).ne'
    dsimp [halfPlus,halfMinus] at hn ⊢
    fun_prop (disch := assumption)
  have hA0 : halfCircleA x 0=(Real.sqrt (1+x))⁻¹ := by
    simp only [halfCircleA,halfPlus,halfMinus,zero_div,Real.sin_zero,Real.cos_zero,
      zero_pow (by decide : 2≠0),one_pow,mul_one,mul_zero,sub_zero]
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one,one_div]
  have hZ0 : halfCircleZ x 0=Complex.I := by simp [halfCircleZ,halfMinus]
  obtain ⟨O,hpair⟩ := PoissonSteps.explicit_circle_orbit halfCircleA halfCircleZ x hx
    hAp (fun a => (hAd a).1) (fun a => (hAd a).2)
    (fun a => (hZd a).1) (fun a => (hZd a).2)
    (fun t ht a => half_reflection_norm t a (abs_lt.mpr ht))
    (fun t ht a => (half_reflection_level t a (abs_lt.mpr ht)).1)
    (fun a => R halfFlux a (4*x)/2) hσc (half_reflection_circle x hx).2.2 hA0 hZ0
  have hwm : ∀ a : ℝ, O.orbit.w ((∫ b in (0:ℝ)..a, R halfFlux b (4*x)/2 : ℝ):ℂ)=
      (halfCircleW x a:ℂ) := by
    intro a
    let t : ℝ := ∫ b in (0:ℝ)..a, R halfFlux b (4*x)/2
    have hreg := O.real_regular hx.2 t
    have hupa : O.orbit.u (t:ℂ)=Complex.I*halfCircleA x a := congrArg Prod.fst (hpair a)
    have hp : O.orbit.u t≠ -Complex.I := by
      rw [hupa]
      intro he
      have hi := congrArg Complex.im he
      simp at hi
      linarith [hAp x (abs_lt.mp hx.2) a]
    change O.orbit.w (t:ℂ)=(halfCircleW x a:ℂ)
    rw [O.orbit.multiplier t hreg.2.2.1 hp,hupa]
    exact (half_reflection_level x a hx.2).2
  refine ⟨O.orbit,?_,?_,?_,O.exact_strip hx⟩
  · intro a
    exact ⟨congrArg Prod.fst (hpair a),congrArg Prod.snd (hpair a),hwm a⟩
  · intro a
    refine ⟨?_,intervalIntegral.integral_hasDerivAt_right (hσc.intervalIntegrable 0 a) hσc.stronglyMeasurable.stronglyMeasurableAtFilter hσc.continuousAt⟩
    rw [(half_circle_clock x a hx.2).1]
    exact div_pos (inv_pos.mpr (Real.sqrt_pos.mpr
      (mul_pos (half_factors x a hx.2).1 (half_factors x a hx.2).2.1))) (by norm_num)
  · intro Φ hΦ
    have hwc : Continuous (fun v : ℝ => O.orbit.w v) := by
      apply continuous_iff_continuousAt.mpr
      intro v
      have h := (O.exact_strip hx).2.2.2 (v:ℂ) (by simpa using (PoissonSteps.complementary_modulus x hx).2)
      exact h.1.continuousAt.comp Complex.continuous_ofReal.continuousAt
    have hWc : Continuous (fun a => (halfCircleW x a:ℂ)) := by
      apply continuous_iff_continuousAt.mpr
      intro a
      have hAc := (hAd a).2.continuousAt
      have hn : halfCircleA x a+1≠0 := by linarith [hAp x (abs_lt.mp hx.2) a]
      exact Complex.continuous_ofReal.continuousAt.comp ((hAc.sub continuousAt_const).div
        (hAc.add continuousAt_const) hn)
    have hApperiod (a : ℝ) : halfCircleA x (a+2*Real.pi)=halfCircleA x a := by
      simp [halfCircleA,halfMinus,halfPlus,show (a+2*Real.pi)/2=a/2+Real.pi by ring]
    have hWp : Function.Periodic (fun a => (halfCircleW x a:ℂ)) (2*Real.pi) := by
      intro a
      simp only [halfCircleW,hApperiod]
    have hσp : Function.Periodic (fun a => R halfFlux a (4*x)/2) (2*Real.pi) := by
      intro a
      change R halfFlux (a+2*Real.pi) (4*x)/2=R halfFlux a (4*x)/2
      rw [prop5a _ _ (abs_lt.mp hx.2),prop5a _ _ (abs_lt.mp hx.2)]
      simp [halfClock]
    have he := PoissonSteps.elapsed_pushforward_test (fun v : ℝ => O.orbit.w v)
      (fun a => (halfCircleW x a:ℂ)) (fun a => R halfFlux a (4*x)/2)
      (2*Real.pi) (4*K x) hwc hWc hσc hWp hσp
      (by convert! (half_joint_stops x hx.2).2.2 using 1 <;> congr 1 <;> ring) hwm Φ hΦ
    convert! he using 1
    congr 2
    funext a
    ring

/-- Example 7.4: the half-flux strip height for an actual complete
two-coordinate level orbit; its boundaries are physical horizontal lines. -/
theorem half_strip_height (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) :
    ∃ Γ : CompleteLevelOrbit halfFlux x,
      0<Kperp x ∧
      (∀ v : ℝ, ‖Γ.w ((v:ℂ)+Complex.I*Kperp x)‖=1) ∧
      (∀ v : ℝ, ‖Γ.w ((v:ℂ)-Complex.I*Kperp x)‖=1) ∧
      ∀ t : ℂ, |t.im|<Kperp x → AnalyticAt ℂ Γ.w t ∧ ‖Γ.w t‖<1 := by
  -- Example 7.4: Proposition 7.2 supplies the complete orbit. Its printed
  -- quartic and second-order equations give the imaginary descent and
  -- the comparison at (i,0). No physical line meets the open descent.
  obtain ⟨Γ,hpair,htime,hmeasure,hstrip⟩ := half_reflection_elapsed_orbit x hx
  exact ⟨Γ,hstrip⟩

/-- Example 8.4: both cut-path bonds have length √3. -/
theorem third_cut_bonds : chord thirdFlux 1 = Real.sqrt 3 ∧
    chord thirdFlux 2 = Real.sqrt 3 := by
  -- Example 8.4: the two cut bonds are equal; their product is 3
  -- (the cut-path identities of Lemma 2.2(i)), so both are √3.
  have hp : chord thirdFlux 1 * chord thirdFlux 2 = 3 := by
    simpa [thirdFlux, Finset.prod_range_succ] using prop1_chord_product thirdFlux
  have hr : chord thirdFlux 1 = chord thirdFlux 2 := by
    simpa [thirdFlux] using prop1_chord_reflection thirdFlux 1 (by decide) (by decide)
  have hs : chord thirdFlux 1 = Real.sqrt 3 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    change chord thirdFlux 1 ^ 2 = 3
    rw [hr] at hp ⊢
    nlinarith [hp, hr]
  exact ⟨hs, hr ▸ hs⟩

/-- Example 8.4: the real middle-root branch. -/
theorem third_density_expansion : ∃ e : ℝ → ℝ,
    AnalyticOnNhd ℝ e band ∧ e 0 = 0 ∧
    (∀ x ∈ band, e x^3-6*e x = 4*x ∧
      g thirdFlux x = 6/(6-3*e x^2)) ∧
    Asymptotics.IsBigO (𝓝 (0:ℝ)) (fun x => e x+2*x/3) (fun x => x^3) ∧
    Asymptotics.IsBigO (𝓝 (0:ℝ)) (fun x => g thirdFlux x-1-2*x^2/9)
      (fun x => x^4) := by
  -- Example 8.4: select the real middle root, use the zero sum of the
  -- three residues, then expand its cubic implicit equation. The exact
  -- remainder identities below give the displayed orders directly.
  let e := ProveExamples.middle
  have hea := ProveExamples.middle_analytic
  have he0 : e 0=0 := ProveExamples.middle_zero
  have heO : Asymptotics.IsBigO (𝓝 (0:ℝ)) e (fun x : ℝ => x) := by
    have hh := ProveExamples.taylor_remainder e (hea 0 (by constructor <;> norm_num)) 1
    simpa [Finset.sum_range_succ,taylor,he0] using hh
  have hb : ∀ᶠ x : ℝ in 𝓝 0, x ∈ band := isOpen_Ioo.mem_nhds (by constructor <;> norm_num)
  have heq (x : ℝ) (hx : x ∈ band) := (ProveExamples.middle_spec x hx).2
  have hg (x : ℝ) (hx : x ∈ band) := ProveExamples.middle_density x hx
  refine ⟨e,hea,he0,?_,?_,?_⟩
  · intro x hx
    exact ⟨heq x hx,hg x hx⟩
  · have hh := (heO.pow 3).const_mul_left (1/6:ℝ)
    apply hh.congr' _ (Filter.Eventually.of_forall (fun x => rfl))
    filter_upwards [hb] with x hx
    change (1/6)*e x^3 = e x+2*x/3
    linarith [heq x hx]
  · let F : ℝ → ℝ := fun x => g thirdFlux x/4+1/6-e x^2/72
    have hFa : AnalyticAt ℝ F 0 := by
      have ha := density_analytic thirdFlux 0 (by constructor <;> norm_num)
      have he := hea 0 (by constructor <;> norm_num)
      dsimp [F]
      fun_prop
    have hFO : Asymptotics.IsBigO (𝓝 (0:ℝ)) F (fun _ : ℝ => (1:ℝ)) :=
      hFa.continuousAt.isBigO_one ℝ
    have hh := (heO.pow 4).mul hFO
    apply hh.congr' _ (Filter.Eventually.of_forall (fun x => mul_one (x^4)))
    filter_upwards [hb] with x hx
    have heI := (ProveExamples.middle_spec x hx).1
    have he2 : e x^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr
      (abs_le.mpr ⟨heI.1.le,heI.2.le⟩)
    have hgee : (2-e x^2)*g thirdFlux x=2 := by
      rw [hg x hx]
      change (2-e x^2)*(6/(6-3*e x^2))=2
      rw [show 6-3*e x^2=3*(2-e x^2) by ring]
      field_simp [show 2-e x^2 ≠ 0 by linarith]
      <;> ring
    have hxq : 16*x^2=(e x)^2*((e x)^2-6)^2 := by
      calc
        _=(4*x)^2 := by ring
        _=((e x)^3-6*e x)^2 := by rw [heq x hx]
        _=_ := by ring
    dsimp [F]
    linear_combination -((2+e x^2)/4)*hgee+(1/72)*hxq

/-- Example 8.4: subtract the elliptic quadratic coefficient from
the independently obtained middle-root density expansion. -/
theorem _root_.HarperSquare.third_two_steps : centreError thirdFlux 2 = -1/36 := by
  obtain ⟨e,hea,he0,heq,heO,hgO⟩ := third_density_expansion
  have hg : taylor (g thirdFlux) 2 = 2/9 :=
    LayerSteps.quadratic_coefficient_of_remainder (g thirdFlux) (2/9)
      (density_analytic thirdFlux 0 (by constructor <;> norm_num))
      (by simpa only [div_mul_eq_mul_div] using hgO)
  rw [centre_error_taylor, hg, (reference_taylor_coefficients 1).1]
  norm_num [Nat.choose]

def fifthFlux : Flux := ⟨2,5,by decide,by decide,by decide⟩

/-- Remark 8.5: the explicit 2/5 bonds, polynomial, branch calculation,
quartic error and its positive sign, despite the negative whole error. -/
theorem two_fifths_quartic :
    (chord fifthFlux 1)^2 = (5+Real.sqrt 5)/2 ∧
    (chord fifthFlux 4)^2 = (5+Real.sqrt 5)/2 ∧
    (chord fifthFlux 2)^2 = (5-Real.sqrt 5)/2 ∧
    (chord fifthFlux 3)^2 = (5-Real.sqrt 5)/2 ∧
    P fifthFlux = X^5-C 10*X^3+C (5/2*(7+Real.sqrt 5))*X ∧
    (∃ E : ℝ → ℝ, AnalyticOnNhd ℝ E band ∧
      E 0 = Real.sqrt ((5+Real.sqrt 5)/2) ∧
      (∀ x ∈ band, (P fifthFlux).eval (E x) = 4*x ∧
        (∀ e ∈ levelRoots fifthFlux x, (P fifthFlux).derivative.eval e < 0 ↔
          e = E x ∨ e = -E (-x)) ∧
        g fifthFlux x = -5/2*(deriv E x+deriv E (-x))) ∧
      taylor (g fifthFlux) 4 = -25*taylor E 5) ∧
    centreError fifthFlux 4 = (320*Real.sqrt 5-569)/40000 ∧
    0 < centreError fifthFlux 4 ∧
    (∀ x : ℝ, 0 < |x| → |x| < 1 → g fifthFlux x < M x) := by
  -- Remark 8.5: cut bonds and characteristic polynomial; the two negative
  -- inner branches and the zero sum of residues; coefficient reversion at
  -- the positive inner root; subtract the printed reference coefficient.
  -- The final global sign is exactly the preprint's parity comparison.
  rw [show fifthFlux=ProveExamples.twoFifths from rfl]
  have hM : taylor M 4=9/64 := by
    have hh := (reference_taylor_coefficients 2).1
    norm_num [Nat.choose] at hh
    exact hh
  have herr : centreError ProveExamples.twoFifths 4=(320*Real.sqrt 5-569)/40000 := by
    unfold centreError error taylor
    rw [iteratedDeriv_fun_sub
      (density_analytic ProveExamples.twoFifths 0 (by constructor <;> norm_num)).contDiffAt
      reference_analytic_centre.contDiffAt]
    have hg := ProveExamples.fifth_density_coefficient
    have hE := ProveExamples.fifth_inverse_coefficient
    unfold taylor at hg hE hM
    norm_num [smul_eq_mul] at hg hE hM ⊢
    linear_combination hg-25*hE-hM
  refine ⟨ProveExamples.fifth_bonds.1,ProveExamples.fifth_bonds.2.1,
    ProveExamples.fifth_bonds.2.2.1,ProveExamples.fifth_bonds.2.2.2,
    ProveExamples.fifth_polynomial,?_,herr,?_,?_⟩
  · refine ⟨ProveExamples.fifthInner,ProveExamples.fifth_inner_analytic,
      ProveExamples.fifth_inner_zero,?_,ProveExamples.fifth_density_coefficient⟩
    intro x hx
    refine ⟨?_,?_,ProveExamples.fifth_density x hx⟩
    · rw [ProveExamples.fifth_eval]
      exact (ProveExamples.fifth_inner_spec x hx).2
    · exact fun e he => ProveExamples.fifth_negative_roots x hx e he
  · rw [herr]
    have hs := ProveExamples.fifth_constants.1
    apply div_pos _ (by norm_num)
    linarith
  · intro x hx hx1
    -- Remark 8.5 uses the parity comparison (Theorem 1.3) only.
    -- This is the same reflection-circle comparison used in the full
    -- density theorem, taken directly without its other fields.
    have hcmp : PointwiseComparisons := prop16 input_rotation_interface.1
    have hq : Odd ProveExamples.twoFifths.q := by decide
    by_cases hp : 0<x
    · exact (hcmp.odd _ hq x hp
        ((le_abs_self x).trans_lt hx1)).2.2
    · have hn : x<0 := lt_of_le_of_ne (le_of_not_gt hp) (abs_pos.mp hx)
      have hh := (hcmp.odd ProveExamples.twoFifths hq (-x)
        (by linarith) (by linarith [(abs_lt.mp hx1).1])).2.2
      rw [prop1_odd_even _ hq,reference_even] at hh
      exact hh

end HarperSquare.Preprint


