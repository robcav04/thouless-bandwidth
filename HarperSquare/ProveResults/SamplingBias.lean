import HarperSquare.ProveResults.Sampling

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Set
namespace HarperSquare.ProveResults

def biasWeight (ε : ℝ) (k : Circle) : ℝ :=
  1 + ε * Real.cos (Quotient.out k)
def biasMeasure (ε : ℝ) : Measure Circle :=
  AddCircle.haarAddCircle.withDensity (fun k => ENNReal.ofReal (biasWeight ε k))

lemma biasWeight_continuous (ε : ℝ) : Continuous (biasWeight ε) := by
  have h := cosine_continuous 1
  simp only [Nat.cast_one, one_mul] at h
  exact continuous_const.add (continuous_const.mul h)

lemma biasWeight_integrable (ε : ℝ) : Integrable (biasWeight ε) AddCircle.haarAddCircle := by
  simpa using (biasWeight_continuous ε).continuousOn.integrableOn_compact
    (μ := AddCircle.haarAddCircle) isCompact_univ

instance biasMeasure_finite (ε : ℝ) : IsFiniteMeasure (biasMeasure ε) :=
  isFiniteMeasure_withDensity_ofReal (biasWeight_integrable ε).hasFiniteIntegral

lemma biasWeight_nonnegative (ε : ℝ) (hε : 0 < ε ∧ ε < 1) (k : Circle) :
    0 ≤ biasWeight ε k := by
  have h := Real.neg_one_le_cos (Quotient.out k)
  dsimp [biasWeight]
  nlinarith

lemma integral_bias (ε : ℝ) (hε : 0 < ε ∧ ε < 1) (F : Circle → ℂ) :
    (∫ k, F k ∂biasMeasure ε) =
      ∫ k, (biasWeight ε k : ℂ) * F k ∂AddCircle.haarAddCircle := by
  rw [biasMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (biasWeight_continuous ε).measurable.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (biasWeight_nonnegative ε hε _),
    Complex.real_smul]

lemma biasWeight_character (ε : ℝ) (k : Circle) :
    (biasWeight ε k : ℂ) = 1 + (ε : ℂ)/2 * (fourier 1 k + fourier (-1) k) := by
  rw [fourier_neg]
  have hre : (fourier 1 k).re = Real.cos (Quotient.out k) := by
    rw [fourier_out]
    simp [phase, Complex.exp_re]
  simp only [biasWeight, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
  rw [← hre]
  generalize fourier 1 k = z
  apply Complex.ext <;> simp <;> ring

/-- Cosine orthogonality in the example following B.4, written in characters. -/
lemma bias_fourier (ε : ℝ) (hε : 0 < ε ∧ ε < 1) (n : ℤ) :
    (∫ k, fourier n k ∂biasMeasure ε) =
      (if n = 0 then 1 else 0) + (ε : ℂ)/2 *
        ((if n+1 = 0 then 1 else 0) + (if n-1 = 0 then 1 else 0)) := by
  rw [integral_bias ε hε]
  have he : (fun k : Circle => (biasWeight ε k : ℂ) * fourier n k) =
      (fun k => fourier n k + (ε : ℂ)/2 *
        (fourier (n+1) k + fourier (n-1) k)) := by
    funext k
    rw [biasWeight_character]
    rw [fourier_add, show n-1 = n+(-1) by ring, fourier_add]
    ring
  have hi : Integrable (fun k : Circle => (ε : ℂ)/2 *
      (fourier (n+1) k + fourier (n-1) k)) AddCircle.haarAddCircle :=
    ((circle_integrable _ (fourier (n+1))).add
      (circle_integrable _ (fourier (n-1)))).const_mul _
  rw [he, integral_add (circle_integrable _ (fourier n)) hi, integral_const_mul,
    integral_add (circle_integrable _ (fourier (n+1)))
      (circle_integrable _ (fourier (n-1))), haar_fourier, haar_fourier, haar_fourier]

lemma bias_probability (ε : ℝ) (hε : 0 < ε ∧ ε < 1) :
    IsProbabilityMeasure (biasMeasure ε) := by
  have hh := bias_fourier ε hε 0
  simp only [fourier_zero, integral_const, smul_eq_mul, mul_one] at hh
  norm_num at hh
  refine ⟨?_⟩
  apply (ENNReal.toReal_eq_one_iff _).mp
  exact_mod_cast hh

lemma bias_cosine_first (ε : ℝ) (hε : 0 < ε ∧ ε < 1) :
    (∫ k, Real.cos (Quotient.out k) ∂biasMeasure ε) = ε/2 := by
  letI := bias_probability ε hε
  have hh := congrArg Complex.re (bias_fourier ε hε 1)
  have hc := cosine_moment_re (biasMeasure ε) 1
  simp only [Nat.cast_one, one_mul] at hc
  rw [hc] at hh
  simpa using hh

lemma bias_cosine_higher (ε : ℝ) (hε : 0 < ε ∧ ε < 1) (n : ℕ) (hn : 2 ≤ n) :
    (∫ k, Real.cos ((n : ℝ) * Quotient.out k) ∂biasMeasure ε) = 0 := by
  letI := bias_probability ε hε
  have hh := congrArg Complex.re (bias_fourier ε hε (n : ℤ))
  rw [cosine_moment_re] at hh
  simpa [show n ≠ 0 by omega, show (n : ℤ) ≠ 0 by omega, show (n : ℤ)+1 ≠ 0 by omega,
    show (n : ℤ)-1 ≠ 0 by omega] using hh

lemma bias_reflection (ε : ℝ) (hε : 0 < ε ∧ ε < 1) :
    Measure.map (fun k : Circle => -k) (biasMeasure ε) = biasMeasure ε := by
  letI := bias_probability ε hε
  letI : IsProbabilityMeasure (Measure.map (fun k : Circle => -k) (biasMeasure ε)) :=
    ⟨by rw [Measure.map_apply continuous_neg.measurable MeasurableSet.univ]; simp⟩
  apply measure_eq_of_fourier
  intro n
  rw [integral_map continuous_neg.measurable.aemeasurable
    (fourier n).continuous.aestronglyMeasurable]
  simp only [fourier_neg_point]
  rw [integral_conj, bias_fourier ε hε]
  split_ifs <;> simp [map_ofNat]

end HarperSquare.ProveResults
