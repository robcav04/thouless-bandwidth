import HarperSquare.BandLaw
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

noncomputable section
open scoped Topology ENNReal ComplexConjugate
open MeasureTheory Set
namespace HarperSquare.ProveResults

abbrev Circle := AddCircle (2 * Real.pi)
instance circle_period_positive : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Appendix B.4: the characters on the momentum circle, in the paper's normalization. -/
lemma fourier_phase (n : ℤ) (k : ℝ) :
    fourier n (k : Circle) = phase ((n : ℝ) * k) := by
  rw [fourier_coe_apply]
  unfold phase
  congr 1
  push_cast
  field_simp

lemma fourier_out (n : ℤ) (k : Circle) :
    fourier n k = phase ((n : ℝ) * Quotient.out k) := by
  have h : ((Quotient.out k : ℝ) : Circle) = k := Quotient.out_eq k
  rw [← h, fourier_phase]
  rw [h]

lemma cosine_continuous (n : ℕ) :
    Continuous (fun k : Circle => Real.cos ((n : ℝ) * Quotient.out k)) := by
  have h : (fun k : Circle => Real.cos ((n : ℝ) * Quotient.out k)) =
      (fun k => (fourier (n : ℤ) k).re) := by
    funext k
    rw [fourier_out]
    simp [phase, Complex.exp_re]
  rw [h]
  exact Complex.continuous_re.comp (fourier (n : ℤ)).continuous

lemma uniform_eq_haar :
    Measure.map (fun k : ℝ => (k : Circle)) wrapProbability = AddCircle.haarAddCircle := by
  rw [wrapProbability, Measure.map_smul _ (by fun_prop)]
  have h := (AddCircle.measurePreserving_mk (2 * Real.pi) 0).map_eq
  simp only [zero_add] at h
  rw [h, AddCircle.volume_eq_smul_haarAddCircle, smul_smul]
  rw [ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_smul]

lemma circle_integrable (ν : Measure Circle) [IsFiniteMeasure ν] (F : C(Circle, ℂ)) :
    Integrable F ν := by
  simpa using (F.continuous.continuousOn.integrableOn_compact
    (μ := ν) isCompact_univ)

def circleIntegral (ν : Measure Circle) [IsProbabilityMeasure ν] : C(Circle, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun F => ∫ k, F k ∂ν
      map_add' := fun F G => integral_add (circle_integrable ν F) (circle_integrable ν G)
      map_smul' := fun c F => integral_smul c F } 1
    (fun F => by
      simpa using norm_integral_le_of_norm_le_const
        (μ := ν) (f := fun k => F k)
        (Filter.Eventually.of_forall (fun k => F.norm_coe_le_norm k)))

/-- The last step of Proposition B.4: uniform density of trigonometric polynomials. -/
lemma measure_eq_of_fourier (ν μ : Measure Circle)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (h : ∀ n : ℤ, (∫ k, fourier n k ∂ν) = ∫ k, fourier n k ∂μ) : ν = μ := by
  have hd : Dense (Submodule.span ℂ (range (fourier (T := 2 * Real.pi))) :
      Set C(Circle, ℂ)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact span_fourier_closure_eq_top
  have he : circleIntegral ν = circleIntegral μ :=
    ContinuousLinearMap.ext_on hd (by rintro _ ⟨n, rfl⟩; exact h n)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro F
  let G : C(Circle, ℂ) := ⟨fun k => (F k : ℂ),
    Complex.continuous_ofReal.comp F.continuous⟩
  have hh := congrArg (fun L : C(Circle, ℂ) →L[ℂ] ℂ => (L G).re) he
  change (∫ k, (F k : ℂ) ∂ν).re = (∫ k, (F k : ℂ) ∂μ).re at hh
  simpa only [integral_complex_ofReal, Complex.ofReal_re] using hh

lemma fourier_neg_point (n : ℤ) (k : Circle) :
    fourier n (-k) = conj (fourier n k) := by
  simp only [fourier_apply, smul_neg, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

/-- Reflection in -k kills the sine moments, as in the last paragraph of B.4. -/
lemma imaginary_moment_zero (ν : Measure Circle) [IsProbabilityMeasure ν]
    (hneg : Measure.map (fun k : Circle => -k) ν = ν) (n : ℤ) :
    (∫ k, fourier n k ∂ν).im = 0 := by
  have hi := circle_integrable ν (fourier n)
  have he : (∫ k, fourier n k ∂ν) = conj (∫ k, fourier n k ∂ν) := by
    calc
      _ = ∫ k, fourier n k ∂Measure.map (fun k : Circle => -k) ν := by rw [hneg]
      _ = ∫ k, fourier n (-k) ∂ν := integral_map continuous_neg.measurable.aemeasurable
        (fourier n).continuous.aestronglyMeasurable
      _ = conj (∫ k, fourier n k ∂ν) := by
        simp only [fourier_neg_point]
        exact integral_conj
  have hh := congrArg Complex.im he
  simp only [Complex.conj_im] at hh
  linarith

lemma cosine_moment_re (ν : Measure Circle) [IsProbabilityMeasure ν] (n : ℕ) :
    (∫ k, fourier (n : ℤ) k ∂ν).re =
      ∫ k, Real.cos ((n : ℝ) * Quotient.out k) ∂ν := by
  calc
    _ = ∫ k, (fourier (n : ℤ) k).re ∂ν :=
      (integral_re (circle_integrable ν (fourier (n : ℤ)))).symm
    _ = _ := ?_
  congr 1
  funext k
  rw [fourier_out]
  simp [phase, Complex.exp_re]

lemma haar_fourier (n : ℤ) :
    (∫ k : Circle, fourier n k ∂AddCircle.haarAddCircle) = if n = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) n) 0
  simpa [fourierCoeff, Pi.single_apply, eq_comm] using h

lemma haar_cosine (n : ℕ) (hn : 1 ≤ n) :
    (∫ k : Circle, Real.cos ((n : ℝ) * Quotient.out k)
      ∂AddCircle.haarAddCircle) = 0 := by
  rw [← cosine_moment_re, haar_fourier, if_neg (by omega)]
  rfl

lemma fourier_pi (n : ℕ) : fourier (n : ℤ) (Real.pi : Circle) = (-1 : ℂ)^n := by
  rw [fourier_phase]
  unfold phase
  push_cast
  rw [show (n : ℂ) * Real.pi * Complex.I =
      n * ((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]

lemma fourier_flip (n : ℕ) (k : Circle) :
    fourier (n : ℤ) ((Real.pi : Circle) - k) =
      (-1 : ℂ)^n * conj (fourier (n : ℤ) k) := by
  calc
    _ = fourier (n : ℤ) (Real.pi : Circle) * fourier (n : ℤ) (-k) := by
      simp only [fourier_apply, sub_eq_add_neg, smul_add, AddCircle.toCircle_add,
        Circle.coe_mul]
    _ = _ := by rw [fourier_pi, fourier_neg_point]

/-- The additional reflection at odd q kills exactly the odd cosine moments. -/
lemma odd_cosine_moment_zero (ν : Measure Circle) [IsProbabilityMeasure ν]
    (hflip : Measure.map (fun k : Circle => (Real.pi : Circle) - k) ν = ν)
    (n : ℕ) (hn : Odd n) :
    (∫ k, Real.cos ((n : ℝ) * Quotient.out k) ∂ν) = 0 := by
  have he : (∫ k, fourier (n : ℤ) k ∂ν) =
      (-1 : ℂ)^n * conj (∫ k, fourier (n : ℤ) k ∂ν) := by
    calc
      _ = ∫ k, fourier (n : ℤ) k
          ∂Measure.map (fun k : Circle => (Real.pi : Circle) - k) ν := by rw [hflip]
      _ = ∫ k, fourier (n : ℤ) ((Real.pi : Circle) - k) ∂ν :=
        integral_map (continuous_const.sub continuous_id).measurable.aemeasurable
          (fourier (n : ℤ)).continuous.aestronglyMeasurable
      _ = _ := by simp only [fourier_flip]; rw [integral_const_mul, integral_conj]
  rw [hn.neg_one_pow] at he
  have hh := congrArg Complex.re he
  rw [cosine_moment_re] at hh
  simp only [neg_one_mul, Complex.neg_re, Complex.conj_re] at hh
  rw [cosine_moment_re] at hh
  linarith

/-- B.4's final paragraph, with all cosine moments now zero. -/
lemma uniform_of_cosines (ν : Measure Circle) [IsProbabilityMeasure ν]
    (hneg : Measure.map (fun k : Circle => -k) ν = ν)
    (hcos : ∀ n : ℕ, 1 ≤ n →
      (∫ k, Real.cos ((n : ℝ) * Quotient.out k) ∂ν) = 0) :
    ν = AddCircle.haarAddCircle := by
  apply measure_eq_of_fourier
  intro n
  rw [haar_fourier]
  by_cases hn : n = 0
  · subst n
    simp [fourier_zero]
  rw [if_neg hn]
  have hp (m : ℕ) (hm : 1 ≤ m) : (∫ k, fourier (m : ℤ) k ∂ν) = 0 := by
    apply Complex.ext
    · simpa only [Complex.zero_re, cosine_moment_re] using hcos m hm
    · exact imaginary_moment_zero ν hneg m
  rcases le_or_gt 0 n with hnpos | hnneg
  · lift n to ℕ using hnpos
    exact hp n (by omega)
  · have he : n = -(n.natAbs : ℤ) := by omega
    rw [he]
    simp only [fourier_neg]
    rw [integral_conj, hp n.natAbs (by omega), map_zero]

end HarperSquare.ProveResults
