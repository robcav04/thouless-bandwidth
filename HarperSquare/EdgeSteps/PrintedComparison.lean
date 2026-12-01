import HarperSquare.EdgeSteps.GroupedMoments
import HarperSquare.EdgeSteps.PrintedCoefficients
import HarperSquare.ProveResults.RateDiskCoefficients
import HarperSquare.ProveResults.RateLog

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Set Filter
namespace HarperSquare.EdgeSteps
open ProveResults

/-- Proposition 9.1 Step 3: positivity bounds the two truncated integrals;
the common constant cancels, and the radius then tends to one. -/
lemma normalised_positive_disk_comparison (F G : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hG : AnalyticOnNhd ℂ G (Metric.ball 0 1))
    (hFP : ∀ z : ℂ, ‖z‖ < 1 → 0 < (F z).re)
    (hGP : ∀ z : ℂ, ‖z‖ < 1 → 0 < (G z).re)
    (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hc : ∀ n : ℕ, 1 ≤ n → n ≤ N → ‖diskCoefficient (F-G) n‖ ≤ δ)
    (d : ℝ) (hd : |d| < 1) :
    (1-|d|^N)^2*|(F (d:ℂ)).re-(G (d:ℂ)).re| ≤
      4*|d|^N*(G (d:ℂ)).re+N*δ := by
  have hrad (a : ℝ) (ha : 0 ≤ a ∧ a < 1) :
      (1-|d|^N)^2*|(F ((a:ℂ)*d)).re-(G ((a:ℂ)*d)).re| ≤
        4*|d|^N*(G ((a:ℂ)*d)).re+N*δ := by
    exact truncated_intensity_comparison _ _ _ _ (|d|^N) (N*δ)
      (pow_nonneg (abs_nonneg d) N)
      (radialIntensity_bounds F hF hFP a ha d hd N).1
      (radialIntensity_bounds F hF hFP a ha d hd N).2
      (radialIntensity_bounds G hG hGP a ha d hd N).1
      (radialIntensity_bounds G hG hGP a ha d hd N).2
      (grouped_radial_difference F G hF hG hF0 hG0 a ha d hd N δ hδ hc)
  have hfd : ContinuousAt F (d:ℂ) := (hF _ (by simpa using hd)).continuousAt
  have hgd : ContinuousAt G (d:ℂ) := (hG _ (by simpa using hd)).continuousAt
  have harg : Tendsto (fun a : ℝ => (a:ℂ)*(d:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 (d:ℂ)) := by
    simpa only [Complex.ofReal_one, one_mul] using
      ((Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mul_const (d:ℂ)).mono_left
        (show 𝓝[<] (1:ℝ) ≤ 𝓝 (1:ℝ) from nhdsWithin_le_nhds)
  have hfr : Tendsto (fun a : ℝ => (F ((a:ℂ)*d)).re) (𝓝[<] 1) (𝓝 (F (d:ℂ)).re) :=
    (Complex.continuous_re.continuousAt (x := F (d:ℂ))).tendsto.comp (hfd.tendsto.comp harg)
  have hgr : Tendsto (fun a : ℝ => (G ((a:ℂ)*d)).re) (𝓝[<] 1) (𝓝 (G (d:ℂ)).re) :=
    (Complex.continuous_re.continuousAt (x := G (d:ℂ))).tendsto.comp (hgd.tendsto.comp harg)
  have hlim : Tendsto (fun a : ℝ =>
      (1-|d|^N)^2*|(F ((a:ℂ)*d)).re-(G ((a:ℂ)*d)).re| -
        (4*|d|^N*(G ((a:ℂ)*d)).re+N*δ)) (𝓝[<] (1:ℝ))
      (𝓝 ((1-|d|^N)^2*|(F (d:ℂ)).re-(G (d:ℂ)).re| -
        (4*|d|^N*(G (d:ℂ)).re+N*δ))) := ((tendsto_const_nhds.mul
    ((hfr.sub hgr).abs)).sub
      ((tendsto_const_nhds.mul hgr).add_const (N*δ)))
  have he : ∀ᶠ a : ℝ in 𝓝[<] 1,
      (1-|d|^N)^2*|(F ((a:ℂ)*d)).re-(G ((a:ℂ)*d)).re| -
        (4*|d|^N*(G ((a:ℂ)*d)).re+N*δ) ≤ 0 := by
    have ha0 : ∀ᶠ a : ℝ in 𝓝 (1:ℝ), 0 < a := Ioi_mem_nhds (by norm_num)
    have ha1 : ∀ᶠ a : ℝ in 𝓝[<] 1, a < 1 := self_mem_nhdsWithin
    filter_upwards [ha1,ha0.filter_mono nhdsWithin_le_nhds] with a ha ha0
    exact sub_nonpos.mpr (hrad a ⟨ha0.le,ha⟩)
  exact sub_nonpos.mp (le_of_tendsto hlim he)

/-- The diameter comparison with the printed N/sqrt(q) noise. -/
lemma rate_diameter_printed (f : Flux) (N : ℕ)
    (hN : N ≤ ⌊Real.log f.q/(2*Real.log (160*Lambda f))⌋₊)
    (d : ℝ) (hd : |d| < 1) :
    (1-|d|^N)^2*|g f (diskLevel d)-M (diskLevel d)| ≤
      4*|d|^N*M (diskLevel d)+(N:ℝ)/(Real.sqrt (f.q:ℝ)) := by
  obtain ⟨F,hF,hP,h0,hr,hc⟩ := sharp_disk_data f N (rate_floor_power f N hN)
  have hh := normalised_positive_disk_comparison F referenceDisk hF referenceDisk_analytic
    hP referenceDisk_positive h0 referenceDisk_zero N (Real.sqrt (f.q:ℝ))⁻¹ (by positivity)
      (fun n hn hnN => (hc n hnN).1.trans (hc n hnN).2) d hd
  simpa only [hr d hd,referenceDisk_real d hd,Complex.ofReal_re,div_eq_mul_inv] using hh

/-- Equation (9.3), before absorbing the noise in the final rate. -/
lemma rate_interior_printed (f : Flux) (N : ℕ) (hN : 2 ≤ N)
    (hfloor : N ≤ ⌊Real.log f.q/(2*Real.log (160*Lambda f))⌋₊)
    (d : ℝ) (hd : |d| < 1) (hs : (N:ℝ)⁻¹ ≤ 1-|d|) :
    |g f (diskLevel d)-M (diskLevel d)| ≤ (5/(1-Real.exp (-1))^2)*
      (Real.exp (-(N:ℝ)*(1-|d|))*M (diskLevel d)+(N:ℝ)/Real.sqrt (f.q:ℝ)) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he : Real.exp (-1:ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsN : 1 ≤ (N:ℝ)*(1-|d|) := by
    have hh := mul_le_mul_of_nonneg_left hs hn.le
    rw [mul_inv_cancel₀ hn.ne'] at hh
    exact hh
  have hpow := diameter_power_exp N d hd
  have hsmall : |d|^N ≤ Real.exp (-1:ℝ) := hpow.trans (Real.exp_le_exp.mpr (by linarith))
  have hden : (1-Real.exp (-1))^2 ≤ (1-|d|^N)^2 := by
    nlinarith [pow_nonneg (abs_nonneg d) N]
  have hbase := rate_diameter_printed f N hfloor d hd
  have hM := reference_nonnegative (diskLevel d)
  have hb : (1-Real.exp (-1))^2*|g f (diskLevel d)-M (diskLevel d)| ≤
      4*Real.exp (-(N:ℝ)*(1-|d|))*M (diskLevel d)+(N:ℝ)/Real.sqrt (f.q:ℝ) := by
    calc
      _ ≤ (1-|d|^N)^2*|g f (diskLevel d)-M (diskLevel d)| :=
        mul_le_mul_of_nonneg_right hden (abs_nonneg _)
      _ ≤ _ := hbase.trans (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 4)) hM) le_rfl)
  have hdenp : 0 < (1-Real.exp (-1))^2 := sq_pos_of_pos (by linarith)
  have hm : 0 ≤ Real.exp (-(N:ℝ)*(1-|d|))*M (diskLevel d) := mul_nonneg (Real.exp_pos _).le hM
  have hnoise : 0 ≤ (N:ℝ)/Real.sqrt (f.q:ℝ) := by positivity
  calc
    _ ≤ (4*Real.exp (-(N:ℝ)*(1-|d|))*M (diskLevel d)+(N:ℝ)/Real.sqrt (f.q:ℝ))/(1-Real.exp (-1))^2 :=
      (le_div_iff₀ hdenp).mpr (by nlinarith)
    _ ≤ (5*(Real.exp (-(N:ℝ)*(1-|d|))*M (diskLevel d)+(N:ℝ)/Real.sqrt (f.q:ℝ)))/(1-Real.exp (-1))^2 :=
      div_le_div_of_nonneg_right (by nlinarith) hdenp.le
    _ = _ := by ring

/-- Only after (9.3), the floor relation makes its N/sqrt(q) noise
negligible in the final weighted and integral rate estimates. -/
lemma printed_noise_negligible (f : Flux) (N : ℕ) (hN : 1 ≤ N)
    (hfloor : N ≤ ⌊Real.log f.q/(2*Real.log (160*Lambda f))⌋₊) :
    (N:ℝ)/Real.sqrt (f.q:ℝ) ≤ (N:ℝ)⁻¹^2 := by
  have hq : 0 < (f.q:ℝ) := by exact_mod_cast f.q_pos
  have hL := Lambda_one_le f
  have hp := rate_floor_power f N hfloor
  have hs2 := Real.sq_sqrt hq.le
  have hb : 0 < (160*Lambda f)^N := by positivity
  have hroot : (160*Lambda f)^N ≤ Real.sqrt (f.q:ℝ) := by
    rw [show 2*N = N*2 by omega,pow_mul] at hp
    nlinarith [Real.sqrt_nonneg (f.q:ℝ)]
  have h160 : (160:ℝ)^N ≤ (160*Lambda f)^N := by gcongr; linarith
  calc
    _ ≤ (N:ℝ)/(160*Lambda f)^N :=
      div_le_div_of_nonneg_left (by positivity) hb hroot
    _ ≤ (N:ℝ)/(160:ℝ)^N :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h160
    _ ≤ _ := rate_exponential_negligible N hN

end HarperSquare.EdgeSteps
