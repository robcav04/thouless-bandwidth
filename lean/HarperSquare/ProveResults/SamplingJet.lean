import HarperSquare.ProveResults.SamplingMeasure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

/-- Finite Fourier reconstruction, used to extract a coefficient from the
locally uniform Fourier series of Proposition B.4. -/
lemma finite_fourier_reconstruction (H : ℝ → ℂ) (hc : Continuous H)
    (hp : Function.Periodic H (2*Real.pi)) (s : Finset ℤ)
    (hz : ∀ n ∉ s, StopProofs.clockCoeff H n = 0) (k : ℝ) :
    H k = ∑ n ∈ s, StopProofs.clockCoeff H n * phase ((n:ℝ)*k) := by
  let G : C(Circle,ℂ) := ⟨hp.lift, continuous_coinduced_dom.mpr hc⟩
  have he (n : ℤ) : fourierCoeff G n = StopProofs.clockCoeff H n := by
    rw [fourierCoeff_eq_intervalIntegral G n 0]
    simp only [zero_add, G, ContinuousMap.coe_mk, Function.Periodic.lift_coe,
      fourier_phase, Int.cast_neg, smul_eq_mul, StopProofs.clockCoeff,
      one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
  have hs : Summable (fourierCoeff G) := summable_of_ne_finset_zero
    (s := s) (fun n hn => by rw [he]; exact hz n hn)
  have hi := (has_pointwise_sum_fourier_series_of_summable hs (k:Circle)).tsum_eq
  rw [tsum_eq_sum (s := s) (fun n hn => by rw [he, hz n hn, zero_smul])] at hi
  change G (k:Circle) = _
  rw [← hi]
  apply Finset.sum_congr rfl
  intro n hn
  rw [he, smul_eq_mul, fourier_phase]

def scanJet (f : Flux) (d : ℕ) (k : ℝ) : ℂ :=
  (4:ℂ)^d * (((Nat.factorial d:ℝ)⁻¹):ℂ) *
    iteratedDeriv d (fun t : ℝ => (R f k t:ℂ)) 0

lemma scanJet_continuous (f : Flux) (d : ℕ) : Continuous (scanJet f d) :=
  continuous_const.mul (LayerProofs.response_derivative_continuous f d)

lemma scanJet_periodic (f : Flux) (d : ℕ) :
    Function.Periodic (scanJet f d) (2*Real.pi) := by
  intro k
  dsimp [scanJet]
  exact congrArg (fun z : ℂ => (4:ℂ)^d * (((Nat.factorial d:ℝ)⁻¹):ℂ) * z)
    (LayerProofs.response_derivative_periodic f d k)

lemma clockCoeff_const_mul (c : ℂ) (H : ℝ → ℂ) (n : ℤ) :
    StopProofs.clockCoeff (fun k => c*H k) n = c*StopProofs.clockCoeff H n := by
  unfold StopProofs.clockCoeff
  simp_rw [show ∀ k, phase (-(n:ℝ)*k)*(c*H k) = c*(phase (-(n:ℝ)*k)*H k) by
    intro k; ring]
  rw [intervalIntegral.integral_const_mul]
  ring

lemma scanJet_coefficient (f : Flux) (d : ℕ) (n : ℤ) :
    StopProofs.clockCoeff (scanJet f d) n = Preprint.scaledLayerTaylor f n d := by
  rw [show scanJet f d = (fun k =>
      ((4:ℂ)^d * (((Nat.factorial d:ℝ)⁻¹):ℂ)) *
        iteratedDeriv d (fun t : ℝ => (R f k t:ℂ)) 0) from rfl,
    clockCoeff_const_mul]
  change _ * ((2*Real.pi:ℂ)⁻¹ * ∫ k in (0:ℝ)..2*Real.pi,
    phase (-(n:ℝ)*k)*iteratedDeriv d (fun t : ℝ => (R f k t:ℂ)) 0) = _
  rw [← LayerProofs.layer_derivative_integral]
  rw [Preprint.scaledLayerTaylor, taylor_dilate]
  simp only [layerTaylor, taylor, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_inv]
  ring

lemma scanJet_fourier (f : Flux) (d : ℕ) (k : ℝ) :
    scanJet f d k = ∑ n ∈ Finset.Icc (-(d:ℤ)) d,
      Preprint.scaledLayerTaylor f n d * phase ((n:ℝ)*k) := by
  have h := finite_fourier_reconstruction (scanJet f d) (scanJet_continuous f d)
    (scanJet_periodic f d) (Finset.Icc (-(d:ℤ)) d) (by
      intro n hn
      rw [scanJet_coefficient]
      apply (Preprint.taylor_cost f n d).1
      simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      intro h
      obtain ⟨m, hm⟩ := h
      have hnat : d < n.natAbs := by omega
      omega) k
  simpa only [scanJet_coefficient] using h

lemma sampling_taylor_scan (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ)
    (hs : ∀ᵐ k ∂μ, k ∈ Icc a b) (f : Flux) (d : ℕ) :
    taylor (fun x : ℝ => ∫ k, (R f k (4*x):ℂ) ∂μ) d =
      ∫ k, scanJet f d k ∂μ := by
  have he : (fun x : ℝ => ∫ k, (R f k (4*x):ℂ) ∂μ) =
      (fun x : ℝ => (fun t => ∫ k, (R f k t:ℂ) ∂μ) (4*x)) := rfl
  rw [he, taylor_dilate (fun t : ℝ => ∫ k, (R f k t:ℂ) ∂μ) 4 d, taylor,
    sampling_iteratedDeriv_integral μ a b hs _ (LayerProofs.response_analytic f)
      d 0 (by norm_num)]
  simp only [Complex.real_smul, ← integral_const_mul, scanJet]
  apply integral_congr_ae
  filter_upwards with k
  simp only [Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_inv]
  ring

end HarperSquare.ProveResults
