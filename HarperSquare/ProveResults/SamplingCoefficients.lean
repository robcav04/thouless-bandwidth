import HarperSquare.ProveResults.SamplingJet

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

def liftedCosineMoment (μ : Measure ℝ) (n : ℕ) : ℝ := ∫ k, Real.cos ((n:ℝ)*k) ∂μ

lemma samplingLift_cosineMoment (ν : Measure Circle) (n : ℕ) :
    liftedCosineMoment (samplingLift ν) n =
      ∫ k, Real.cos ((n:ℝ)*Quotient.out k) ∂ν := by
  rw [liftedCosineMoment, samplingLift]
  have hm : AEStronglyMeasurable (fun k : ℝ => Real.cos ((n:ℝ)*k))
      (Measure.map samplingRepresentative ν) := (by fun_prop : Continuous
        (fun k : ℝ => Real.cos ((n:ℝ)*k))).aestronglyMeasurable
  rw [integral_map samplingRepresentative_measurable.aemeasurable hm]
  apply integral_congr_ae
  filter_upwards with k
  have hh : phase ((n:ℝ)*samplingRepresentative k) = phase ((n:ℝ)*Quotient.out k) := by
    have h₁ := fourier_phase (n:ℤ) (samplingRepresentative k)
    rw [samplingRepresentative_coe] at h₁
    simpa only [Int.cast_natCast] using h₁.symm.trans (fourier_out (n:ℤ) k)
  have he := congrArg Complex.re hh
  simpa only [phase, Complex.exp_ofReal_mul_I_re] using he

lemma symmetric_sum_pairs (F : ℤ → ℂ) (d : ℕ) :
    (∑ n ∈ Finset.Icc (-(d:ℤ)) d, F n) =
      F 0 + ∑ n ∈ Finset.range d, (F (n+1:ℕ) + F (-((n+1:ℕ):ℤ))) := by
  classical
  induction d with
  | zero => simp
  | succ d ih =>
    have he : Finset.Icc (-(↑(d+1):ℤ)) (↑(d+1):ℤ) =
        insert (-(↑(d+1):ℤ)) (insert (↑(d+1):ℤ) (Finset.Icc (-(d:ℤ)) d)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h₁ : (↑(d+1):ℤ) ∉ Finset.Icc (-(d:ℤ)) d := by
      simp only [Finset.mem_Icc]; omega
    have h₂ : (-(↑(d+1):ℤ)) ∉ insert (↑(d+1):ℤ) (Finset.Icc (-(d:ℤ)) d) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [he, Finset.sum_insert h₂, Finset.sum_insert h₁, ih, Finset.sum_range_succ]
    ring

lemma phase_cosine_pair (r : ℝ) : phase r + phase (-r) = (2*Real.cos r:ℝ) := by
  rw [LayerProofs.phase_real_imag, LayerProofs.phase_real_imag,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Integrating the symmetric cosine polynomial in B.4. -/
lemma integrated_cosine_polynomial (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a b : ℝ) (hs : ∀ᵐ k ∂μ, k ∈ Icc a b) (A : ℤ → ℂ)
    (hA : ∀ n : ℤ, A (-n) = A n) (d : ℕ) :
    (∫ k, ∑ n ∈ Finset.Icc (-(d:ℤ)) d, A n * phase ((n:ℝ)*k) ∂μ) =
      A 0 + 2*∑ n ∈ Finset.range d, (liftedCosineMoment μ (n+1):ℂ)*A (n+1:ℕ) := by
  have he (k : ℝ) : (∑ n ∈ Finset.Icc (-(d:ℤ)) d, A n * phase ((n:ℝ)*k)) =
      A 0 + ∑ n ∈ Finset.range d, (2:ℂ)*(Real.cos ((n+1:ℕ)*k):ℂ)*A (n+1:ℕ) := by
    rw [symmetric_sum_pairs]
    have hp0 : phase 0 = 1 := by simp [phase]
    simp only [Int.cast_zero, zero_mul, hp0, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [hA]
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul]
    rw [← mul_add, phase_cosine_pair]
    push_cast
    ring
  have hi (n : ℕ) : Integrable (fun k => (2:ℂ)*(Real.cos ((n+1:ℕ)*k):ℂ)*A (n+1:ℕ)) μ :=
    supported_continuous_integrable μ a b hs _ (by fun_prop)
  simp_rw [he]
  rw [integral_add (integrable_const _) (integrable_finset_sum _ (fun n _ => hi n)),
    integral_const, integral_finset_sum _ (fun n _ => hi n)]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_mul_const, integral_const_mul, integral_complex_ofReal]
  dsimp [liftedCosineMoment]
  ring

lemma scaledLayer_negative (f : Flux) (n : ℤ) (d : ℕ) :
    Preprint.scaledLayerTaylor f (-n) d = Preprint.scaledLayerTaylor f n d := by
  have he : (fun x : ℝ => B f (-n) (4*x)) =ᶠ[𝓝 0] (fun x => B f n (4*x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-1) 1 by norm_num)] with x hx
    exact layers_negative prop7 f n (4*x) (by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith [abs_lt.mpr hx])
  unfold Preprint.scaledLayerTaylor taylor
  rw [he.iteratedDeriv_eq]

lemma scaledLayer_zero (f : Flux) (d : ℕ) :
    Preprint.scaledLayerTaylor f 0 d = ((taylor M d:ℝ):ℂ) := by
  have hh := mean_taylor_scaled mean_interface.mean f d
  simpa only [Preprint.scaledLayerTaylor, taylor_dilate, Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_ofNat, layerTaylor] using hh

/-- B.4, extraction of degree d after integration: only |n| ≤ d survive. -/
lemma sampling_taylor_cosine_sum (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a b : ℝ) (hs : ∀ᵐ k ∂μ, k ∈ Icc a b) (f : Flux) (d : ℕ) :
    taylor (fun x : ℝ => ∫ k, (R f k (4*x):ℂ) ∂μ) d =
      ((taylor M d:ℝ):ℂ) + 2*∑ n ∈ Finset.range d,
        (liftedCosineMoment μ (n+1):ℂ)*Preprint.scaledLayerTaylor f (n+1:ℕ) d := by
  rw [sampling_taylor_scan μ a b hs]
  simp_rw [scanJet_fourier]
  rw [integrated_cosine_polynomial μ a b hs _ (fun n => scaledLayer_negative f n d),
    scaledLayer_zero]

end HarperSquare.ProveResults
