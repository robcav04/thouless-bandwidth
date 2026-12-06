import HarperSquare.ProveResults.SamplingNecessity

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

lemma uniform_circle_integral (ν : Measure Circle) [IsProbabilityMeasure ν]
    (F : ℕ → C(Circle,ℂ)) (G : C(Circle,ℂ))
    (hu : TendstoUniformly (fun n k => F n k) G atTop) :
    Tendsto (fun n => ∫ k, F n k ∂ν) atTop (𝓝 (∫ k, G k ∂ν)) := by
  have hc : Tendsto F atTop (𝓝 G) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
      (fun K _ => hu.tendstoUniformlyOn)
  exact (circleIntegral ν).continuous.continuousAt.tendsto.comp hc

lemma lifted_scan_average (ν : Measure Circle) (f : Flux) (x : ℝ) (hx : x ∈ band) :
    (∫ k, (R f k (4*x):ℂ) ∂samplingLift ν) =
      ((∫ k : Circle, R f (Quotient.out k) (4*x) ∂ν):ℂ) := by
  have hh := samplingLift_integral ν (scanCircle f x hx)
  rw [show (fun k : ℝ => scanCircle f x hx (k:Circle)) =
      (fun k : ℝ => (R f k (4*x):ℂ)) by funext k; exact scanCircle_coe f x hx k] at hh
  simp only [scanCircle_out, integral_complex_ofReal] at hh
  simpa only [integral_complex_ofReal] using hh

/-- Proposition B.4, sufficiency: integrate the uniformly convergent
cosine series. Every nonconstant term is killed by its indicated moment. -/
lemma sampling_sufficiency (ν : Measure Circle) [IsProbabilityMeasure ν]
    (f : Flux) (x : ℝ) (hx : x ∈ band)
    (hu : TendstoUniformly
      (fun n : ℕ => fun k : ℝ => ∑ l ∈ Finset.Icc (-(n:ℤ)) n,
        B f l (4*x)*phase ((l:ℝ)*k)) (fun k => (R f k (4*x):ℂ)) atTop)
    (hkill : ∀ n : ℕ, 1 ≤ n →
      liftedCosineMoment (samplingLift ν) n = 0 ∨ B f (n:ℤ) (4*x) = 0) :
    (∫ k : Circle, R f (Quotient.out k) (4*x) ∂ν) = M x := by
  let P : ℕ → C(Circle,ℂ) := fun n =>
    ∑ l ∈ Finset.Icc (-(n:ℤ)) n, (B f l (4*x)) • fourier l
  have hP (n : ℕ) (k : ℝ) : P n (k:Circle) =
      ∑ l ∈ Finset.Icc (-(n:ℤ)) n, B f l (4*x)*phase ((l:ℝ)*k) := by
    simp only [P, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, fourier_phase]
  have hout (n : ℕ) (k : Circle) : P n k =
      ∑ l ∈ Finset.Icc (-(n:ℤ)) n, B f l (4*x)*phase ((l:ℝ)*Quotient.out k) := by
    have hh := hP n (Quotient.out k)
    simpa only [Quotient.out_eq] using hh
  have hu' : TendstoUniformly (fun n k => P n k) (scanCircle f x hx) atTop := by
    convert hu.comp (Quotient.out : Circle → ℝ) using 1
    · funext n k; exact hout n k
    · funext k; exact scanCircle_out f x hx k
  have hlimit := uniform_circle_integral ν P (scanCircle f x hx) hu'
  have ht : |4*x| < 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith [abs_lt.mpr hx]
  have hconstant (n : ℕ) : (∫ k, P n k ∂ν) = (M x:ℂ) := by
    rw [← samplingLift_integral ν (P n)]
    simp_rw [hP]
    rw [integrated_cosine_polynomial (samplingLift ν) 0 (2*Real.pi)
      (samplingLift_supported ν) _ (fun l => layers_negative prop7 f l (4*x) ht)]
    have hz : (∑ i ∈ Finset.range n,
        (liftedCosineMoment (samplingLift ν) (i+1):ℂ)*B f (i+1:ℕ) (4*x)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rcases hkill (i+1) (by omega) with hm | hb
      · rw [hm, Complex.ofReal_zero, zero_mul]
      · rw [hb, mul_zero]
    rw [hz, mul_zero, add_zero, mean_interface.mean f x hx]
  have he : (∫ k, scanCircle f x hx k ∂ν) = (M x:ℂ) := by
    apply tendsto_nhds_unique hlimit
    simpa only [hconstant] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (M x:ℂ)) atTop (𝓝 (M x:ℂ)))
  simp only [scanCircle_out, integral_complex_ofReal] at he
  exact Complex.ofReal_injective he

end HarperSquare.ProveResults
