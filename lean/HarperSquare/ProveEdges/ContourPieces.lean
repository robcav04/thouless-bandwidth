import HarperSquare.ProveEdges.UpperPieces
import HarperSquare.ProveEdges.BoundaryArcs

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Complex Set Filter
namespace HarperSquare.ProveEdges

def regularUpperBoundary (bad : Finset ℝ) : Set ℂ :=
  {w | 0 ≤ w.im ∧ (w.im = 0 → w.re ∉ bad)}

lemma upper_mem_regularBoundary (bad : Finset ℝ) (w : ℂ) (hw : 0 < w.im) :
    w ∈ regularUpperBoundary bad := ⟨hw.le, fun he => (hw.ne' he).elim⟩

lemma upper_piece_from_boundary (F : ℂ → ℂ) (bad : Finset ℝ)
    (hF : ∀ w : ℂ, 0 < w.im → AnalyticAt ℂ F w)
    (hc : ContinuousOn F (regularUpperBoundary bad))
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 2 γ)
    (hpath : MapsTo γ (Icc (0:ℝ) 1) (regularUpperBoundary bad)) :
    (∫ t in (0:ℝ)..1, deriv γ t*F (γ t)) =
      radialEnergyIntegral F (γ 0)-radialEnergyIntegral F (γ 1) := by
  apply upper_smooth_piece_balance F hF γ hγ (fun t ht => (hpath ht).1)
  apply hc.mono
  rintro w (hw | ⟨t, ht, rfl⟩)
  · exact upper_mem_regularBoundary bad w hw
  · exact hpath ht

lemma straight_boundary_piece (F : ℂ → ℂ) (bad : Finset ℝ)
    (hF : ∀ w : ℂ, 0 < w.im → AnalyticAt ℂ F w)
    (hc : ContinuousOn F (regularUpperBoundary bad))
    (a b : ℝ) (hab : a ≤ b) (havoid : ∀ c ∈ bad, c ∉ Icc a b) :
    (∫ t in a..b, F (t:ℂ)) =
      radialEnergyIntegral F (a:ℂ)-radialEnergyIntegral F (b:ℂ) := by
  let γ : ℝ → ℂ := fun t => (a:ℂ)+((b-a:ℝ):ℂ)*(t:ℂ)
  have hγ : ContDiff ℝ 2 γ :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hpath : MapsTo γ (Icc (0:ℝ) 1) (regularUpperBoundary bad) := by
    intro t ht
    have hh : a ≤ a+(b-a)*t ∧ a+(b-a)*t ≤ b := by
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hab) ht.1,
        mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ht.2)]
    refine ⟨by simp [γ], ?_⟩
    intro _ he
    apply havoid (a+(b-a)*t) (by simpa [γ] using he)
    exact hh
  have hder (t : ℝ) : deriv γ t = ((b-a:ℝ):ℂ) := by
    have hh := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (((b-a:ℝ):ℂ))).const_add (a:ℂ)
    simpa [γ] using hh.deriv
  have hsub : (∫ t in (0:ℝ)..1, deriv γ t*F (γ t)) = ∫ t in a..b, F (t:ℂ) := by
    simp_rw [hder]
    rw [intervalIntegral.integral_const_mul]
    have hh := intervalIntegral.smul_integral_comp_mul_add (fun t : ℝ => F (t:ℂ))
      (a := (0:ℝ)) (b := 1) (b-a) a
    convert hh using 1
    · simp only [Complex.real_smul]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      congr 1
      dsimp [γ]
      push_cast
      ring
    · congr 1 <;> ring
  have hh := upper_piece_from_boundary F bad hF hc γ hγ hpath
  rw [hsub] at hh
  simpa [γ] using hh

lemma circular_boundary_piece (F : ℂ → ℂ) (bad : Finset ℝ)
    (hF : ∀ w : ℂ, 0 < w.im → AnalyticAt ℂ F w)
    (hc : ContinuousOn F (regularUpperBoundary bad))
    (c : ℂ) (r a b : ℝ)
    (hpath : MapsTo (fun θ => c+circleMap 0 r θ) (uIcc a b) (regularUpperBoundary bad)) :
    (∫ θ in a..b, (circleMap 0 r θ*Complex.I)*F (c+circleMap 0 r θ)) =
      radialEnergyIntegral F (c+circleMap 0 r a)-
        radialEnergyIntegral F (c+circleMap 0 r b) := by
  let γ : ℝ → ℂ := fun t => c+circleMap 0 r (a+(b-a)*t)
  have hθ : ContDiff ℝ 2 (fun t : ℝ => a+(b-a)*t) := by fun_prop
  have hγ : ContDiff ℝ 2 γ := by
    dsimp [γ, circleMap]
    exact contDiff_const.add (contDiff_const.add (contDiff_const.mul
      (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const))))
  have hp : MapsTo γ (Icc (0:ℝ) 1) (regularUpperBoundary bad) := by
    intro t ht
    apply hpath
    rcases le_total a b with hab | hba
    · rw [uIcc_of_le hab]
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hab) ht.1,
        mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ht.2)]
    · rw [uIcc_of_ge hba]
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hba) ht.1,
        mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr ht.2)]
  have hder (t : ℝ) : deriv γ t = ((b-a:ℝ):ℂ)*(circleMap 0 r (a+(b-a)*t)*Complex.I) := by
    have hh := ((hasDerivAt_circleMap 0 r (a+(b-a)*t)).scomp t
      (((hasDerivAt_id t).const_mul (b-a)).const_add a)).const_add c
    simpa [γ, Complex.real_smul, mul_comm] using hh.deriv
  have hsub : (∫ t in (0:ℝ)..1, deriv γ t*F (γ t)) =
      ∫ θ in a..b, (circleMap 0 r θ*Complex.I)*F (c+circleMap 0 r θ) := by
    simp_rw [hder, mul_assoc]
    rw [intervalIntegral.integral_const_mul]
    have hh := intervalIntegral.smul_integral_comp_mul_add
      (fun θ : ℝ => (circleMap 0 r θ*Complex.I)*F (c+circleMap 0 r θ))
      (a := (0:ℝ)) (b := 1) (b-a) a
    convert hh using 1 <;>
      simp only [Complex.real_smul, γ, mul_zero, add_zero, zero_add, mul_one, sub_add_cancel,
        add_sub_cancel_left]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [add_comm ((b-a)*t) a]
    ring
    all_goals
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      ring
  have hh := upper_piece_from_boundary F bad hF hc γ hγ hp
  rw [hsub] at hh
  simpa [γ] using hh

end HarperSquare.ProveEdges
