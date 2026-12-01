import HarperSquare.ProveEdges.BoundaryRegularity
import HarperSquare.ProveEdges.GapCoarea

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Complex Set
namespace HarperSquare.ProveEdges

/-- The real boundary contribution is supported on the gaps,
Proposition 9.2, Steps 2a–2b (the finitely many tips are assigned zero). -/
lemma boundary_integrand_real_value (f : Flux) (x E : ℝ) :
    (boundaryEnergyIntegrand f x (E:ℂ)).re =
      if 1 < |(P f).eval E/4| then
        FoldProofs.exteriorWeight ((P f).eval E/4)/(1-x/((P f).eval E/4)) else 0 := by
  let s : ℝ := (P f).eval E/4
  change (boundaryEnergyIntegrand f x (E:ℂ)).re =
    if 1 < |s| then FoldProofs.exteriorWeight s/(1-x/s) else 0
  by_cases ho : 1 < |s|
  · have hsn : s ≠ 0 := by intro hz; rw [hz, abs_zero] at ho; norm_num at ho
    have hroot : energyBoundaryRoot f E = ((realSign s*Real.sqrt (s^2-1):ℝ):ℂ) := by
      rw [energyBoundaryRoot, if_neg (by simpa using not_lt.mpr ho.le), energyLevel_real]
      exact bandRoot_real_exterior s ho
    have hs : (s-x)*realSign s = |s| * (1-x/s) := by
      rcases hsn.lt_or_gt with hn | hp
      · simp only [realSign, if_neg (not_lt.mpr hn.le), if_pos hn, abs_of_neg hn]
        field_simp
        <;> ring
      · simp only [realSign, if_pos hp, abs_of_pos hp]
        field_simp
        <;> ring
    rw [if_pos ho, boundaryEnergyIntegrand, hroot, energyLevel_real,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
    change ((s-x)*(realSign s*Real.sqrt (s^2-1)))⁻¹ =
      FoldProofs.exteriorWeight s/(1-x/s)
    rw [← mul_assoc, hs]
    simp only [FoldProofs.exteriorWeight, mul_inv_rev, div_eq_mul_inv]
    ring
  · rw [if_neg ho]
    by_cases hi : |s| < 1
    · have hroot : energyBoundaryRoot f E = Complex.I*(realSign ((P f).derivative.eval E):ℂ)*
          (Real.sqrt (1-s^2):ℂ) := by simp [energyBoundaryRoot, hi, s]
      rw [boundaryEnergyIntegrand, hroot, energyLevel_real]
      simp [Complex.inv_re, Complex.mul_re, Complex.mul_im]
    · have hs : |s| = 1 := le_antisymm (le_of_not_gt ho) (le_of_not_gt hi)
      have hsn : s ≠ 0 := by intro hz; rw [hz, abs_zero] at hs; norm_num at hs
      have hroot : energyBoundaryRoot f E = 0 := by
        rw [energyBoundaryRoot, if_neg (by simpa using hi), energyLevel_real]
        apply eq_zero_of_pow_eq_zero (n := 2)
        rw [bandRoot_sq (s:ℂ) (by exact_mod_cast hsn)]
        have hsq : s^2 = 1 := by nlinarith [sq_abs s]
        rw [← Complex.ofReal_pow, hsq, Complex.ofReal_one, sub_self]
      simp [boundaryEnergyIntegrand, hroot]

lemma weighted_gap_energy_value (f : Flux) (x E : ℝ) :
    weightedGapKernel x ((P f).eval E/4) =
      (1-x^2)*(boundaryEnergyIntegrand f x (E:ℂ)).re := by
  rw [boundary_integrand_real_value]
  unfold weightedGapKernel
  simp only [exterior, Set.mem_setOf_eq]
  by_cases hs : 1 < |(P f).eval E/4|
  · rw [if_pos hs, if_pos hs, FoldProofs.heightKernel]
    simp only [div_eq_mul_inv]
    ring
  · simp [hs, exterior]

lemma boundary_real_integrable (f : Flux) (x : ℝ) (hx : x ∈ band) :
    MeasureTheory.Integrable (fun E : ℝ => (boundaryEnergyIntegrand f x (E:ℂ)).re) := by
  have hi := real_coarea_integrable_reverse f (weightedGapKernel x)
    (weightedGapKernel_measurable x) (weightedGapKernel_integrable f x hx)
  have hc : 1-x^2 ≠ 0 := ne_of_gt (by
    have hh := (sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)
    linarith)
  have he : (fun E => weightedGapKernel x ((P f).eval E/4)) =
      fun E : ℝ => (1-x^2)*(boundaryEnergyIntegrand f x (E:ℂ)).re :=
    by funext E; exact weighted_gap_energy_value f x E
  rw [he] at hi
  exact (MeasureTheory.integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc)
    (fun E : ℝ => (boundaryEnergyIntegrand f x (E:ℂ)).re)).mp hi

/-- Coarea followed by λ=1/s is precisely the absolutely continuous
term of the contour balance, Proposition 9.2, Step 3. -/
lemma weighted_boundary_coarea (f : Flux) (x : ℝ) :
    (f.q:ℝ)/4*(1-x^2)*(∫ E : ℝ, (boundaryEnergyIntegrand f x (E:ℂ)).re) =
      Real.pi*FoldProofs.continuousFoldHeight (densityMeasure (foldDensity f)) x := by
  have hh := real_coarea_test f (weightedGapKernel x) (weightedGapKernel_measurable x)
  rw [weighted_gap_reciprocal_integral] at hh
  simp_rw [weighted_gap_energy_value] at hh
  rw [MeasureTheory.integral_const_mul] at hh
  nlinarith only [hh]

end HarperSquare.ProveEdges
