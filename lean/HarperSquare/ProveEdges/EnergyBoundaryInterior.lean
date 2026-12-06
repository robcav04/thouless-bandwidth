import HarperSquare.ProveEdges.EnergyBoundary

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Complex Set Filter
namespace HarperSquare.ProveEdges

/-- The sign of P' selects the local analytic boundary branch in the
upper energy plane, including the real boundary: 9.2, Steps 2b–2c. -/
lemma energyBoundaryRoot_interior_germ (f : Flux) (E : ℝ)
    (hE : |(P f).eval E/4| < 1) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A (E:ℂ) ∧ A (E:ℂ) = energyBoundaryRoot f E ∧
      energyBoundaryRoot f =ᶠ[𝓝[{w : ℂ | 0 ≤ w.im}] (E:ℂ)] A := by
  let s : ℝ := (P f).eval E/4
  let d : ℝ := (P f).derivative.eval E
  let σ : ℝ := realSign d
  have hd : d ≠ 0 := real_energy_interior_regular f E hE
  have hσ : σ = -1 ∨ σ = 1 := by
    rcases hd.lt_or_gt with hn | hp
    · left; simp [σ, realSign, hn, not_lt.mpr hn.le]
    · right; simp [σ, realSign, hp]
  have hσsq : σ^2 = 1 := realSign_sq_of_ne_zero d hd
  have hσd : 0 < σ*d := by
    rcases hd.lt_or_gt with hn | hp
    · simpa [σ, realSign, hn, not_lt.mpr hn.le] using neg_pos.mpr hn
    · simp [σ, realSign, hp]
  let A : ℂ → ℂ := fun w => (σ:ℂ)*upperBandBranch (energyLevel f w)
  have hA : AnalyticAt ℂ A (E:ℂ) := by
    have hh : AnalyticAt ℂ upperBandBranch (energyLevel f E) := by
      rw [energyLevel_real]
      exact upperBandBranch_analytic s hE
    exact analyticAt_const.mul (hh.comp (f := energyLevel f) (energyLevel_analytic f E))
  have hval : A (E:ℂ) = energyBoundaryRoot f E := by
    rw [energyBoundaryRoot, if_pos (by simpa using And.intro (Complex.ofReal_im E) hE)]
    dsimp [A]
    rw [energyLevel_real, upperBandBranch_real s hE]
    dsimp [s, σ, d]
    ring
  refine ⟨A, hA, hval, ?_⟩
  have hB : Tendsto (fun w : ℂ => σ*polynomialImSlope (P f) w) (𝓝 (E:ℂ)) (𝓝 (σ*d)) := by
    simpa only [polynomialImSlope_real, d] using
      (((polynomialImSlope_continuous (P f)).const_mul σ).tendsto (E:ℂ))
  have hS : Tendsto (fun w : ℂ => |(energyLevel f w).re|) (𝓝 (E:ℂ)) (𝓝 |s|) := by
    simpa only [Function.comp_def, energyLevel_real, Complex.ofReal_re, s] using
      (continuous_abs.continuousAt.comp
        (Complex.continuous_re.continuousAt.comp (energyLevel_analytic f E).continuousAt)).tendsto
  have hApos : 0 < σ*(A (E:ℂ)).im := by
    dsimp [A]
    rw [energyLevel_real, upperBandBranch_real s hE]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, zero_add, one_mul, add_zero]
    have hsabs : |s| < 1 := hE
    have hsqrt : 0 < Real.sqrt (1-s^2) := Real.sqrt_pos.mpr (by
      have hh := mul_pos (by linarith [abs_lt.mp hsabs] : 0 < 1-s)
        (by linarith [abs_lt.mp hsabs] : 0 < 1+s)
      nlinarith)
    rw [← mul_assoc, ← pow_two, hσsq, one_mul]
    exact hsqrt
  have hAt : Tendsto (fun w : ℂ => σ*(A w).im) (𝓝 (E:ℂ)) (𝓝 (σ*(A (E:ℂ)).im)) :=
    ((Complex.continuous_im.continuousAt.comp hA.continuousAt).const_mul σ).tendsto
  filter_upwards [self_mem_nhdsWithin,
    (hB.eventually (Ioi_mem_nhds hσd)).filter_mono nhdsWithin_le_nhds,
    (hS.eventually (Iio_mem_nhds hE)).filter_mono nhdsWithin_le_nhds,
    (hAt.eventually (Ioi_mem_nhds hApos)).filter_mono nhdsWithin_le_nhds] with w hw hBw hSw hAw
  have hKpos : 0 < σ*(energyBoundaryRoot f w).im := by
    by_cases hi : w.im = 0
    · have he : (w.re:ℂ) = w := by apply Complex.ext <;> simp [hi]
      have hs : |(P f).eval w.re/4| < 1 := by
        rw [← he, energyLevel_real, Complex.ofReal_re] at hSw
        exact hSw
      have hb : 0 < σ*(P f).derivative.eval w.re := by
        rw [← he, polynomialImSlope_real] at hBw
        exact hBw
      have hsig : realSign ((P f).derivative.eval w.re) = σ := by
        rcases hσ with hσ | hσ
        · rw [hσ] at hb
          have hn : (P f).derivative.eval w.re < 0 := by linarith
          simp [realSign, hn, not_lt.mpr hn.le, hσ]
        · rw [hσ] at hb
          have hp : 0 < (P f).derivative.eval w.re := by simpa using hb
          simp [realSign, hp, hσ]
      rw [energyBoundaryRoot, if_pos ⟨hi, hs⟩, hsig]
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, zero_add, mul_zero, add_zero]
      have hsp : 0 < Real.sqrt (1-((P f).eval w.re/4)^2) :=
        Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hs])
      rw [← mul_assoc, ← pow_two, hσsq, one_mul]
      exact hsp
    · have hup : 0 < w.im := lt_of_le_of_ne hw (Ne.symm hi)
      rw [energyBoundaryRoot_upper f w hup]
      have him := energyLevel_im_slope f w
      have hmul := mul_pos hup hBw
      rcases hσ with hσ | hσ
      · rw [hσ] at hBw hmul ⊢
        have hsneg : (energyLevel f w).im < 0 := by nlinarith
        simpa using neg_pos.mpr (bandRoot_lower_im_neg _ hsneg)
      · rw [hσ] at hBw hmul ⊢
        have hspos : 0 < (energyLevel f w).im := by nlinarith
        simpa using bandRoot_upper_im_pos _ hspos
  apply same_square_of_im_product_pos
  · rw [energyBoundaryRoot_sq f w hw]
    dsimp [A]
    rw [mul_pow, ← Complex.ofReal_pow, hσsq, Complex.ofReal_one, one_mul, upperBandBranch_sq]
  · rcases hσ with hσ | hσ
    · rw [hσ] at hKpos hAw
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · rw [hσ] at hKpos hAw
      exact mul_pos (by simpa using hKpos) (by simpa using hAw)

end HarperSquare.ProveEdges
