import HarperSquare.BandLaw
import HarperSquare.PreprintCentral
import HarperSquare.PreprintSpectral
import HarperSquare.MainSteps.OddHarmonics
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Fintype.EquivFin
import HarperSquare.ProveResults.Sampling
import HarperSquare.ProveResults.SamplingBias
import HarperSquare.ProveResults.ScanBias
import HarperSquare.ProveResults.RateScale
import HarperSquare.ProveResults.WalkIntegral
import HarperSquare.ProveResults.SamplingSufficiency
import HarperSquare.ProveResults.CylinderMarginal
import HarperSquare.ProveResults.RateL1

/-! Statements and deductions in §§1, 3, 5 and 9 and Appendix B of the preprint. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare
namespace Preprint

def windowLength (f : Flux) (a b : ℝ) : ℝ :=
  (f.q:ℝ)*(volume {E : ℝ | a ≤ (P f).eval E/4 ∧ (P f).eval E/4 ≤ b}).toReal

/-- §1, the scaled-level coarea normalization (also the window clause in Theorem 1.1). -/
theorem window_coarea (f : Flux) (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    windowLength f a b = 4*(∫ x in a..b, g f x) := by
  -- §1, the window formula before Theorem 1.1: use the energy
  -- pushforward coarea identity and then the scaled-level factor 4.
  have hm := congrArg (fun μ : Measure ℝ => μ (Icc a b)) (prop1_coarea f)
  have hmeas : Measurable (fun E : ℝ => (P f).eval E/4) :=
    ((P f).continuous.div_const 4).measurable
  rw [energyMeasure, Measure.smul_apply, Measure.map_apply hmeas measurableSet_Icc] at hm
  have h := congrArg ENNReal.toReal hm
  simp only [smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (show 0 ≤ (f.q:ℝ)/4 by positivity)] at h
  rw [density_interval_mass f a b ha hb hab] at h
  change (f.q:ℝ)/4 * (volume {E : ℝ |
    a ≤ (P f).eval E/4 ∧ (P f).eval E/4 ≤ b}).toReal = _ at h
  dsimp [windowLength]
  linarith

/-- Theorem 1.1, proof Step 2: every window error is at most four
times the whole-band L¹ error; the bound is independent of its endpoints. -/
lemma window_error_le_L1 (f : Flux) (a b : ℝ)
    (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |windowLength f a b-4*(∫ x in a..b, M x)| ≤
      4*(∫ x in closedBand, |error f x|) := by
  have hsub : Icc a b ⊆ closedBand := fun x hx =>
    ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
  have hg := (show IntegrableOn (g f) closedBand volume from density_integrable_band f).mono_set hsub
  have hm := (show IntegrableOn M closedBand volume from reference_integrable_band).mono_set hsub
  have hi := (density_integrable_band f).sub reference_integrable_band
  rw [window_coarea f a b ha hab hb, ← mul_sub, abs_mul,
    show |(4:ℝ)| = 4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    ← integral_sub hg hm]
  calc
    |∫ x in Icc a b, g f x-M x| ≤ ∫ x in Icc a b, |error f x| := by
      simpa only [error, Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x => g f x-M x)
    _ ≤ ∫ x in closedBand, |error f x| :=
      setIntegral_mono_set hi.norm (Eventually.of_forall (fun x => abs_nonneg _))
        (Eventually.of_forall (fun x hx => hsub hx))

/-- Theorem 1.1: convergence uniform in both window endpoints, including the tips. -/
theorem uniform_window_limit :
    ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ f : Flux, Q ≤ f.q →
      ∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 →
        |windowLength f a b-4*(∫ x in a..b, M x)| < ε := by
  -- Theorem 1.1, proof Step 2: apply the L¹ limit with ε/4.
  intro ε hε
  obtain ⟨Q, hQ⟩ := density_theorem.convergence.l1
    (ε/4) (by positivity)
  refine ⟨Q, fun f hf a b ha hab hb => ?_⟩
  have he := hQ f hf
  change lpError f 1 closedBand < ENNReal.ofReal (ε/4) at he
  have hi := (density_integrable_band f).sub reference_integrable_band
  change Integrable (error f) (volume.restrict closedBand) at hi
  have hid : lpError f 1 closedBand =
      ENNReal.ofReal (∫ x in closedBand, |error f x|) := by
    rw [lpError, ENNReal.ofReal_one,
      eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    simp only [Real.norm_eq_abs]
  rw [hid] at he
  have hsmall := (ENNReal.ofReal_lt_ofReal_iff (show 0 < ε/4 by positivity)).mp he
  exact (window_error_le_L1 f a b ha hab hb).trans_lt (by linarith)

/-- §1, Krasovsky's integrated conjecture in both absolute and relative error,
uniformly in p and every nonzero half-window, however small. -/
theorem krasovsky_relative_windows :
    ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ f : Flux, Q ≤ f.q →
      ∀ x : ℝ, 0 < x → x ≤ 1 →
        |windowLength f 0 x/(4*(∫ s in (0:ℝ)..x, M s))-1| < ε ∧
        |windowLength f (-x) 0/(4*(∫ s in (0:ℝ)..x, M s))-1| < ε := by
  -- §1, paragraph following Theorem 1.1: small half-windows use
  -- compact uniform error and M ≥ 1; widths ≥ 1/2 use the L¹/window
  -- error and a positive lower bound for the reference integral.
  intro ε hε
  obtain ⟨Q₁, hQ₁⟩ := density_theorem.convergence.weighted (ε/4) (by positivity)
  obtain ⟨Q₂, hQ₂⟩ := uniform_window_limit (2*ε) (by positivity)
  refine ⟨max Q₁ Q₂, fun f hf x hx hx1 => ?_⟩
  have hf₁ := hQ₁ f (le_trans (le_max_left _ _) hf)
  have hf₂ := hQ₂ f (le_trans (le_max_right _ _) hf)
  have hiM : IntervalIntegrable M volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.le).mpr
      ((show IntegrableOn M closedBand volume from reference_integrable_band).mono_set (fun s hs => ⟨by linarith [hs.1], le_trans hs.2 hx1⟩))
  have hM : x ≤ ∫ s in (0:ℝ)..x, M s := by
    have hh := intervalIntegral.integral_mono_on_of_le_Ioo hx.le
      (intervalIntegrable_const (c := (1:ℝ))) hiM
      (fun s hs => ProveSite.reference_lower_bound s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hh
  have hneg : (∫ s in (-x)..0, M s) = ∫ s in (0:ℝ)..x, M s := by
    simpa only [reference_even, neg_zero] using
      (intervalIntegral.integral_comp_neg M (a := (0:ℝ)) (b := x)).symm
  have hD : 0 < 4*(∫ s in (0:ℝ)..x, M s) := by linarith
  have hrel (a b : ℝ) (ha : -x ≤ a) (hab : a ≤ b) (hb : b ≤ x)
      (hlen : b-a = x) (hint : (∫ s in a..b, M s) = ∫ s in (0:ℝ)..x, M s) :
      |windowLength f a b/(4*(∫ s in (0:ℝ)..x, M s))-1| < ε := by
    have ha1 : -1 ≤ a := by linarith
    have hb1 : b ≤ 1 := by linarith
    have hnum : |windowLength f a b-4*(∫ s in (0:ℝ)..x, M s)| <
        ε*(4*(∫ s in (0:ℝ)..x, M s)) := by
      by_cases hxsmall : x ≤ 1/2
      · have hsub : Icc a b ⊆ closedBand := fun s hs => ⟨le_trans ha1 hs.1, le_trans hs.2 hb1⟩
        have hg : IntervalIntegrable (g f) volume a b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            ((show IntegrableOn (g f) closedBand volume from density_integrable_band f).mono_set hsub)
        have hm : IntervalIntegrable M volume a b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            ((show IntegrableOn M closedBand volume from reference_integrable_band).mono_set hsub)
        have hbound : ∀ s ∈ uIoc a b, ‖error f s‖ ≤ 2*weightedError f := by
          intro s hs
          rw [Set.uIoc_of_le hab] at hs
          have hsabs : |s| ≤ 1/2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hsends := abs_le.mp hsabs
          have hsband : s ∈ band := by constructor <;> linarith [hsends.1, hsends.2]
          have hsquare : s^2 ≤ 1/4 := by
            have hh := mul_self_le_mul_self (abs_nonneg s) hsabs
            nlinarith [sq_abs s]
          have hroot : 1/2 ≤ Real.sqrt (1-s^2) := by
            exact Real.le_sqrt_of_sq_le (by nlinarith)
          have hh : |Real.sqrt (1-s^2)*error f s| ≤ weightedError f :=
            le_csSup (weighted_error_bounded f) ⟨s, hsband, rfl⟩
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hh
          rw [Real.norm_eq_abs]
          have hprod := mul_le_mul_of_nonneg_right hroot (abs_nonneg (error f s))
          linarith
        have he := intervalIntegral.norm_integral_le_of_norm_le_const hbound
        rw [Real.norm_eq_abs, hlen, abs_of_pos hx] at he
        have heq : windowLength f a b-4*(∫ s in (0:ℝ)..x, M s) =
            4*(∫ s in a..b, error f s) := by
          rw [window_coarea f a b ha1 hab hb1, ← hint, ← mul_sub,
            ← intervalIntegral.integral_sub hg hm] <;> rfl
        rw [heq, abs_mul, show |(4:ℝ)| = 4 by norm_num]
        have hsmall : weightedError f < ε/4 := (le_abs_self _).trans_lt hf₁
        have hscale := mul_lt_mul_of_pos_right hsmall hx
        have hprofile := mul_le_mul_of_nonneg_left hM hε.le
        nlinarith [hscale, hprofile, mul_pos hε hx]
      · have hh := hf₂ a b ha1 hab hb1
        rw [hint] at hh
        have hlarge : 1/2 < x := lt_of_not_ge hxsmall
        have hscale := mul_lt_mul_of_pos_left hlarge hε
        have hprofile := mul_le_mul_of_nonneg_left hM hε.le
        exact hh.trans_le (by nlinarith [hscale, hprofile])
    have heq : windowLength f a b/(4*(∫ s in (0:ℝ)..x, M s))-1 =
        (windowLength f a b-4*(∫ s in (0:ℝ)..x, M s))/(4*(∫ s in (0:ℝ)..x, M s)) := by
      have hI : (∫ s in (0:ℝ)..x, M s) ≠ 0 := by intro hh; rw [hh] at hD; linarith
      field_simp [hI] <;> ring
    rw [heq, abs_div, abs_of_pos hD]
    exact (div_lt_iff₀ hD).mpr hnum
  exact ⟨hrel 0 x (by linarith) hx.le le_rfl (by ring) rfl,
    hrel (-x) 0 le_rfl (by linarith) hx.le (by ring) hneg⟩

/-- Theorem 3.2(iii): compactly supported positive disk measure, not a point mass,
the full Poisson formula and every Fourier moment. -/
theorem scan_disk_measure (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) :
    ∃ ν : Measure ℂ, ∃ S : Set ℂ, IsCompact S ∧ ν Sᶜ = 0 ∧
      (∀ w ∈ S, ‖w‖ < 1 ∧ (Odd f.q → w.re = 0) ∧
        (Even f.q → w.im = 0 ∧ 0 < chi f*x*w.re)) ∧
      ν univ = ENNReal.ofReal (M x) ∧
      (∀ a : ℂ, ν ≠ ENNReal.ofReal (M x) • Measure.dirac a) ∧
      (∀ k : ℝ, R f k (4*x) = ∫ w : ℂ, (1-‖w‖^2)/‖phase (-k)-w‖^2 ∂ν) ∧
      (∀ ℓ : ℤ, B f ℓ (4*x) = ∫ w : ℂ, w^ℓ.natAbs ∂ν) := by
  -- Theorem 3.2(iii), deduced from Proposition 7.3: push forward
  -- dτ/(2π) along the nonconstant continuous reflection-circle multiplier.
  obtain ⟨Γ⟩ := input_rotation_interface.1 f x hx.1 hx.2
  let c : ℝ := (2*Real.pi)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let μ : Measure ℝ := volume.restrict (Icc 0 Γ.T)
  let ν : Measure ℂ := ENNReal.ofReal c • Measure.map Γ.w μ
  let S : Set ℂ := Γ.w '' Icc 0 Γ.T
  have hS : IsCompact S := isCompact_Icc.image Γ.continuous
  have hiR (H : ℂ → ℝ) (hH : Measurable H) :
      (∫ w, H w ∂ν) = c*(∫ v in (0:ℝ)..Γ.T, H (Γ.w v)) := by
    rw [show ν = ENNReal.ofReal c • Measure.map Γ.w μ from rfl,
      integral_smul_measure, integral_map Γ.continuous.measurable.aemeasurable
        hH.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hc.le, smul_eq_mul]
    rw [intervalIntegral.integral_of_le Γ.positive_period.le,
      ← integral_Icc_eq_integral_Ioc]
  have hiC (H : ℂ → ℂ) (hH : Measurable H) :
      (∫ w, H w ∂ν) = (c:ℂ)*(∫ v in (0:ℝ)..Γ.T, H (Γ.w v)) := by
    rw [show ν = ENNReal.ofReal c • Measure.map Γ.w μ from rfl,
      integral_smul_measure, integral_map Γ.continuous.measurable.aemeasurable
        hH.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hc.le, Complex.real_smul]
    rw [intervalIntegral.integral_of_le Γ.positive_period.le,
      ← integral_Icc_eq_integral_Ioc]
  refine ⟨ν, S, hS, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpre : Γ.w ⁻¹' Sᶜ ∩ Icc 0 Γ.T = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hv.1 ⟨v, hv.2, rfl⟩
    simp only [ν, Measure.smul_apply, Measure.map_apply Γ.continuous.measurable
      hS.measurableSet.compl, μ, Measure.restrict_apply
      (Γ.continuous.measurable hS.measurableSet.compl), hpre, measure_empty, smul_zero]
  · rintro w ⟨v, hv, rfl⟩
    refine ⟨Γ.disk v, fun hq => Γ.odd_imaginary hq v, fun hq => ⟨Γ.even_real hq v, ?_⟩⟩
    have hchi : chi f ≠ 0 := by
      rcases chi_even_values f hq with h | h <;> simp [h]
    have hx0 : x ≠ 0 := abs_pos.mp hx.1
    have hprod : chi f*x ≠ 0 := mul_ne_zero hchi hx0
    have hs := Γ.even_sign hq v
    rcases lt_or_gt_of_ne hprod with hneg | hpos
    · have hw : (Γ.w v).re < 0 := sign_negative (by
        simpa only [realSign, not_lt.mpr hneg.le, hneg, if_false, if_true] using hs)
      exact mul_pos_of_neg_of_neg hneg hw
    · have hw : 0 < (Γ.w v).re := sign_positive (by
        simpa only [realSign, hpos, if_true] using hs)
      exact mul_pos hpos hw
  · have hm : c*Γ.T = M x := by simpa only [c, div_eq_mul_inv, mul_comm] using Γ.mean_time
    simp only [ν, Measure.smul_apply, Measure.map_apply Γ.continuous.measurable
      MeasurableSet.univ, Set.preimage_univ, μ, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, Real.volume_Icc, sub_zero, smul_eq_mul]
    rw [← ENNReal.ofReal_mul hc.le, hm]
  · intro a heq
    -- Nonconstancy on a positive time interval excludes every Dirac law:
    -- the continuous squared distance to a is positive somewhere.
    obtain ⟨u, hu, v, hv, huv⟩ := Γ.varies
    have hex : ∃ v ∈ Icc 0 Γ.T, Γ.w v ≠ a := by
      by_cases h : Γ.w u = a
      · exact ⟨v, hv, fun h' => huv (h.trans h'.symm)⟩
      · exact ⟨u, hu, h⟩
    have hpos : 0 < ∫ v in (0:ℝ)..Γ.T, ‖Γ.w v-a‖^2 := by
      apply intervalIntegral.integral_pos Γ.positive_period
        (((Γ.continuous.sub continuous_const).norm).pow 2).continuousOn
        (fun v _ => sq_nonneg _)
      obtain ⟨v, hv, hne⟩ := hex
      exact ⟨v, hv, sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))⟩
    have hzero : (∫ w : ℂ, ‖w-a‖^2 ∂ν) = 0 := by
      rw [heq, integral_smul_measure, integral_dirac]
      simp
    rw [hiR (fun w => ‖w-a‖^2) (by fun_prop)] at hzero
    exact (mul_pos hc hpos).ne' hzero
  · intro k
    rw [hiR _ (by fun_prop)]
    exact Γ.poisson k
  · intro ℓ
    rw [hiC _ (by fun_prop)]
    simpa only [c, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat] using Γ.layers ℓ

def scanPoisson (k : ℝ) (w : ℂ) : ℝ :=
  (1-‖w‖^2)/‖phase (-k)-w‖^2

/-- The scalar Poisson kernel used in Corollary 3.4. -/
lemma scanPoisson_components (k : ℝ) (w : ℂ) :
    scanPoisson k w = (1-w.re^2-w.im^2)/
      (1-2*w.re*Real.cos k+2*w.im*Real.sin k+w.re^2+w.im^2) := by
  exact MainSteps.poisson_components k w

/-- Corollary 3.4: continuity of the scalar kernel on the compact orbit. -/
lemma scanPoisson_continuous {f : Flux} {x : ℝ} (Γ : RotationCircle f x) (k : ℝ) :
    Continuous (fun v => scanPoisson k (Γ.w v)) := by
  apply (continuous_const.sub (Γ.continuous.norm.pow 2)).div
    ((continuous_const.sub Γ.continuous).norm.pow 2)
  intro v
  apply pow_ne_zero 2
  apply norm_ne_zero_iff.mpr
  intro he
  have heq : Γ.w v = phase (-k) := (sub_eq_zero.mp he).symm
  have hh := Γ.disk v
  simpa [heq, phase, Complex.norm_exp] using hh

/-- Corollary 3.4: a disk point is different from every boundary phase. -/
lemma scanPoisson_den_pos (k : ℝ) (w : ℂ) (hw : ‖w‖ < 1) :
    0 < ‖phase (-k)-w‖^2 := by
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro he
  have heq : w = phase (-k) := (sub_eq_zero.mp he).symm
  simpa [heq, phase, Complex.norm_exp] using hw

/-- Corollary 3.4(i): average the two kernels on the imaginary diameter. -/
lemma scanPoisson_paired (k : ℝ) (w : ℂ) (hw : ‖w‖ < 1) (him : w.re = 0) :
    (scanPoisson k w+scanPoisson (-k) w)/2 =
      (1-w.im^4)/(1+2*w.im^2*Real.cos (2*k)+w.im^4) := by
  exact MainSteps.paired_poisson_formula k w hw him

/-- Corollary 3.4(i): positivity of the paired kernel denominator. -/
lemma paired_den_positive (r c : ℝ) (hr : |r| < 1) (hc : -1 ≤ c) :
    0 < 1+2*r^2*c+r^4 := by
  have hs : r^2 < 1 := (sq_lt_one_iff_abs_lt_one r).mpr hr
  have hp := sq_pos_of_ne_zero (show 1-r^2 ≠ 0 by linarith)
  have hh := mul_nonneg (sq_nonneg r) (show 0 ≤ c+1 by linarith)
  nlinarith

/-- The paired kernel decreases in cos(2k), strictly away from w=0. -/
lemma paired_kernel_comparison (r a b : ℝ) (hr : |r| < 1)
    (ha : -1 ≤ a) (hab : a ≤ b) :
    (1-r^4)/(1+2*r^2*b+r^4) ≤ (1-r^4)/(1+2*r^2*a+r^4) ∧
    (r ≠ 0 → a < b →
      (1-r^4)/(1+2*r^2*b+r^4) < (1-r^4)/(1+2*r^2*a+r^4)) := by
  have hda := paired_den_positive r a hr ha
  have hdb := paired_den_positive r b hr (le_trans ha hab)
  have hs : r^2 < 1 := (sq_lt_one_iff_abs_lt_one r).mpr hr
  have hnum : 0 < 1-r^4 := by
    have hh := mul_pos (show 0 < 1-r^2 by linarith)
      (show 0 < 1+r^2 by positivity)
    nlinarith
  constructor
  · apply (div_le_div_iff₀ hdb hda).mpr
    have hh := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hab)
    nlinarith [mul_nonneg hnum.le hh]
  · intro hr0 hab'
    have hdenlt : 1+2*r^2*a+r^4 < 1+2*r^2*b+r^4 := by
      have hh := mul_pos (sq_pos_of_ne_zero hr0) (sub_pos.mpr hab')
      nlinarith
    exact div_lt_div_of_pos_left hnum hda hdenlt

lemma imaginary_scan_strict (f : Flux) (x : ℝ) (hq : Odd f.q)
    (Γ : RotationCircle f x) (k₁ k₂ : ℝ)
    (ht : |4*x| < 4) (hk : Real.cos (2*k₂) < Real.cos (2*k₁)) :
    R f k₁ (4*x) < R f k₂ (4*x) := by
  -- Corollary 3.4(i): pair k and -k, then integrate the strict scalar
  -- inequality on a nonconstant imaginary reflection circle.
  let J : ℝ → ℝ → ℝ := fun k v =>
    (scanPoisson k (Γ.w v)+scanPoisson (-k) (Γ.w v))/2
  have hJ (k v : ℝ) : J k v =
      (1-(Γ.w v).im^4)/(1+2*(Γ.w v).im^2*Real.cos (2*k)+(Γ.w v).im^4) :=
    scanPoisson_paired k (Γ.w v) (Γ.disk v) (Γ.odd_imaginary hq v)
  have hcJ (k : ℝ) : Continuous (J k) :=
    ((scanPoisson_continuous Γ k).add (scanPoisson_continuous Γ (-k))).div_const 2
  have hR (k : ℝ) : R f k (4*x) = (2*Real.pi)⁻¹ * ∫ v in (0:ℝ)..Γ.T, J k v := by
    have hp := Γ.poisson k
    have hn := Γ.poisson (-k)
    change R f k (4*x) = (2*Real.pi)⁻¹ * ∫ v in (0:ℝ)..Γ.T, scanPoisson k (Γ.w v) at hp
    change R f (-k) (4*x) = (2*Real.pi)⁻¹ * ∫ v in (0:ℝ)..Γ.T, scanPoisson (-k) (Γ.w v) at hn
    rw [prop7.even_k f k (4*x) ht] at hn
    dsimp [J]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      ((scanPoisson_continuous Γ k).intervalIntegrable _ _)
      ((scanPoisson_continuous Γ (-k)).intervalIntegrable _ _)]
    linarith
  have hle (v : ℝ) : J k₁ v ≤ J k₂ v := by
    rw [hJ, hJ]
    exact (paired_kernel_comparison (Γ.w v).im _ _
      ((Complex.abs_im_le_norm _).trans_lt (Γ.disk v))
      (Real.neg_one_le_cos _) hk.le).1
  have hex : ∃ v ∈ Icc 0 Γ.T, J k₁ v < J k₂ v := by
    obtain ⟨a, ha, b, hb, hab⟩ := Γ.varies
    have hex : ∃ v ∈ Icc 0 Γ.T, (Γ.w v).im ≠ 0 := by
      by_cases ha0 : (Γ.w a).im = 0
      · refine ⟨b, hb, fun hb0 => hab ?_⟩
        apply Complex.ext <;> simp [Γ.odd_imaginary hq, ha0, hb0]
      · exact ⟨a, ha, ha0⟩
    obtain ⟨v, hv, hv0⟩ := hex
    refine ⟨v, hv, ?_⟩
    rw [hJ, hJ]
    exact (paired_kernel_comparison (Γ.w v).im _ _
      ((Complex.abs_im_le_norm _).trans_lt (Γ.disk v))
      (Real.neg_one_le_cos _) hk.le).2 hv0 hk
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Γ.positive_period (hcJ k₁).continuousOn (hcJ k₂).continuousOn
    (fun v _ => hle v) hex
  rw [hR, hR]
  exact mul_lt_mul_of_pos_left hi (by positivity)

lemma real_scan_strict (f : Flux) (x : ℝ) (hq : Even f.q)
    (hx : x ≠ 0) (Γ : RotationCircle f x) (k₁ k₂ : ℝ)
    (hk : realSign (chi f*x)*Real.cos k₁ < realSign (chi f*x)*Real.cos k₂) :
    R f k₁ (4*x) < R f k₂ (4*x) := by
  -- Corollary 3.4(ii): on the real radius the scalar Poisson kernel
  -- increases strictly with w cos(k), at every elapsed time.
  have hchi : chi f ≠ 0 := by
    rcases chi_even_values f hq with h | h <;> simp [h]
  have hs0 : realSign (chi f*x) ≠ 0 := by
    have hprod := mul_ne_zero hchi hx
    unfold realSign
    split_ifs <;> norm_num
    exact hprod (by linarith)
  have hpoint (v : ℝ) : scanPoisson k₁ (Γ.w v) < scanPoisson k₂ (Γ.w v) := by
    let r : ℝ := (Γ.w v).re
    have hr : |r| < 1 := (Complex.abs_re_le_norm _).trans_lt (Γ.disk v)
    have hs : realSign r = realSign (chi f*x) := Γ.even_sign hq v
    have hrc : r*Real.cos k₁ < r*Real.cos k₂ := by
      by_cases hrpos : 0 < r
      · have hsign : realSign (chi f*x) = 1 := by rw [← hs]; simp [realSign, hrpos]
        rw [hsign, one_mul, one_mul] at hk
        exact mul_lt_mul_of_pos_left hk hrpos
      · have hrneg : r < 0 := by
          by_contra hn
          have hr0 : r = 0 := by linarith
          apply hs0
          rw [← hs, hr0]
          simp [realSign]
        have hsign : realSign (chi f*x) = -1 := by rw [← hs]; simp [realSign, hrpos, hrneg]
        rw [hsign] at hk
        exact mul_lt_mul_of_neg_left (show Real.cos k₂ < Real.cos k₁ by linarith) hrneg
    have hnum : 0 < 1-r^2 := by nlinarith [(sq_lt_one_iff_abs_lt_one r).mpr hr]
    have hden (k : ℝ) : 0 < 1-2*r*Real.cos k+r^2 := by
      have hp := scanPoisson_den_pos k (Γ.w v) (Γ.disk v)
      have he : ‖phase (-k)-Γ.w v‖^2 = 1-2*r*Real.cos k+r^2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Real.cos_neg, Real.sin_neg, Γ.even_real hq v]
        dsimp [r]
        nlinarith [Real.sin_sq_add_cos_sq k]
      rwa [he] at hp
    have he (k : ℝ) : scanPoisson k (Γ.w v) = (1-r^2)/(1-2*r*Real.cos k+r^2) := by
      simp [scanPoisson_components, Γ.even_real hq v, r]
    rw [he, he]
    exact div_lt_div_of_pos_left hnum (hden k₂) (by linarith)
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Γ.positive_period (scanPoisson_continuous Γ k₁).continuousOn
    (scanPoisson_continuous Γ k₂).continuousOn
    (fun v _ => (hpoint v).le) ⟨0, ⟨le_rfl, Γ.positive_period.le⟩, hpoint 0⟩
  rw [Γ.poisson, Γ.poisson]
  exact mul_lt_mul_of_pos_left hi (by positivity)

/-- Corollary 3.4: strict extrema, with all periodic repetitions understood. -/
theorem extremal_momenta (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) :
    (Odd f.q → (∀ k : ℝ, Real.cos (2*k) ≠ 1 → R f 0 (4*x) < R f k (4*x)) ∧
      (∀ k : ℝ, Real.cos (2*k) ≠ -1 → R f k (4*x) < R f (Real.pi/2) (4*x))) ∧
    (Even f.q → ∀ k₁ k₂ : ℝ,
      realSign (chi f*x)*Real.cos k₁ < realSign (chi f*x)*Real.cos k₂ →
        R f k₁ (4*x) < R f k₂ (4*x)) := by
  -- Corollary 3.4: strict kernel comparison on the reflection circle.
  obtain ⟨Γ⟩ := input_rotation_interface.1 f x hx.1 hx.2
  have ht : |4*x| < 4 := by rw [abs_mul]; norm_num; linarith [hx.2]
  constructor
  · intro hq
    constructor
    · intro k hk
      apply imaginary_scan_strict f x hq Γ 0 k ht
      simpa only [mul_zero, Real.cos_zero] using lt_of_le_of_ne (Real.cos_le_one _) hk
    · intro k hk
      apply imaginary_scan_strict f x hq Γ k (Real.pi/2) ht
      rw [show 2*(Real.pi/2) = Real.pi by ring, Real.cos_pi]
      exact lt_of_le_of_ne (Real.neg_one_le_cos _) (Ne.symm hk)
  · intro hq k₁ k₂ hk
    exact real_scan_strict f x hq (abs_pos.mp hx.1) Γ k₁ k₂ hk

set_option maxHeartbeats 400000 in
/-- Proposition 5.5: the full Fourier inversion, including the second stop
and uniform convergence in momentum. -/
theorem full_fourier_inversion (f : Flux) (t : ℝ) (ht : |t| < 4) :
    TendstoUniformly
      (fun n : ℕ => fun k : ℝ => ∑ ℓ ∈ Finset.Icc (-(n:ℤ)) n,
        B f ℓ t*phase ((ℓ:ℝ)*k)) (fun k => (R f k t:ℂ)) atTop ∧
    HasSum (fun ℓ : ℤ => B f ℓ t) (R f 0 t:ℂ) ∧
    HasSum (fun ℓ : ℤ => (-1:ℂ)^ℓ*B f ℓ t) (R f Real.pi t:ℂ) := by
  -- Proposition 5.5: the analytic periodic scan has absolutely summable
  -- Fourier coefficients. Fourier inversion and the summable majorant
  -- give uniform convergence, including both stopped momenta.
  letI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  let F : ℝ → ℂ := fun k => (R f k t:ℂ)
  have ha (k : ℝ) : AnalyticAt ℝ F k := by
    have hline : AnalyticAt ℝ (fun u : ℝ => (u,t)) k :=
      analyticAt_id.prod analyticAt_const
    have hR : AnalyticAt ℝ (fun u : ℝ => R f u t) k :=
      by
        have hcomp := (prop7_density_analytic f k t ht).comp_of_eq hline rfl
        simpa only [Function.comp_apply] using! hcomp
    have hcast : AnalyticAt ℝ (fun r : ℝ => (r:ℂ)) (R f k t) :=
      Complex.ofRealCLM.analyticAt _
    exact hcast.comp (f := fun u : ℝ => R f u t) hR
  have hp : Function.Periodic F (2*Real.pi) :=
    fun k => congrArg Complex.ofReal (prop7.periodic f k t ht)
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun k => (ha k).continuousAt)
  let H : C(AddCircle (2*Real.pi),ℂ) := ⟨hp.lift, continuous_coinduced_dom.mpr hc⟩
  have hw (ℓ : ℤ) (k : ℝ) :
      (fourier ℓ (k:AddCircle (2*Real.pi)):ℂ) = phase ((ℓ:ℝ)*k) := by
    rw [fourier_coe_apply]
    unfold phase
    congr 1
    push_cast
    field_simp
    <;> ring
  have hcoeff (ℓ : ℤ) : fourierCoeff H ℓ = B f ℓ t := by
    rw [fourierCoeff_eq_intervalIntegral H ℓ 0]
    simp only [zero_add, hw, H, ContinuousMap.coe_mk, Function.Periodic.lift_coe,
      smul_eq_mul, B, F, one_div, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.real_smul, Int.cast_neg]
  have hs : Summable (B f · t) := by
    change Summable (StopProofs.clockCoeff F)
    exact StopProofs.clock_coeff_summable F ha hp
  have hsH : Summable (fourierCoeff H) := hs.congr (fun ℓ => (hcoeff ℓ).symm)
  have hsum (k : ℝ) :
      HasSum (fun ℓ : ℤ => B f ℓ t*phase ((ℓ:ℝ)*k)) (R f k t:ℂ) := by
    have hh := has_pointwise_sum_fourier_series_of_summable hsH (k:AddCircle (2*Real.pi))
    change HasSum (fun ℓ : ℤ => fourierCoeff H ℓ *
      (fourier ℓ (k:AddCircle (2*Real.pi)):ℂ)) (H (k:AddCircle (2*Real.pi))) at hh
    simp_rw [hcoeff, hw] at hh
    exact hh
  have hunif := tendstoUniformly_tsum hs.norm (fun ℓ k => show
      ‖B f ℓ t*phase ((ℓ:ℝ)*k)‖ ≤ ‖B f ℓ t‖ by
    simp [norm_mul, phase, Complex.norm_exp])
  have hid : (fun k : ℝ => ∑' ℓ : ℤ, B f ℓ t*phase ((ℓ:ℝ)*k)) =
      (fun k => (R f k t:ℂ)) := funext (fun k => (hsum k).tsum_eq)
  rw [hid] at hunif
  have hexhaust : Tendsto (fun n : ℕ => Finset.Icc (-(n:ℤ)) n) atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro n m hnm ℓ hℓ
      simp only [Finset.mem_Icc] at hℓ ⊢
      constructor <;> omega
    · intro ℓ
      refine ⟨ℓ.natAbs, ?_⟩
      have hpos : ℓ ≤ (ℓ.natAbs:ℤ) := Int.le_natAbs
      have hneg : -ℓ ≤ (ℓ.natAbs:ℤ) := by
        simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -ℓ))
      simp only [Finset.mem_Icc]
      constructor <;> omega
  refine ⟨fun v hv => hexhaust.eventually (hunif v hv), ?_, ?_⟩
  · simpa [phase] using hsum 0
  · have hwπ (ℓ : ℤ) : phase ((ℓ:ℝ)*Real.pi) = (-1:ℂ)^ℓ := by
      dsimp [phase]
      rw [show (((ℓ:ℝ)*Real.pi:ℝ):ℂ)*Complex.I =
        (ℓ:ℂ)*(Real.pi*Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hh := hsum Real.pi
    simp_rw [hwπ] at hh
    simpa only [mul_comm] using hh

def walkAngularBandwidth (f : Flux) (k : ℝ) : ℝ :=
  (2*f.q:ℝ)/|Real.sin k| *
    (volume {θ : ℝ | θ ∈ Ioc 0 (2*Real.pi) ∧
      |(D f (rapidity k) (phase θ)).re| ≤ 4}).toReal

/-- Corollary 3.6 and its Appendix B proof: angular coarea, exact momentum
average, and both stopped bandwidth limits at every finite reduced flux. -/
theorem walk_bandwidth (f : Flux) :
    (∀ k : ℝ, Real.sin k ≠ 0 →
      walkAngularBandwidth f k = ∫ t in (-4:ℝ)..4, R f k t) ∧
    (2*Real.pi)⁻¹*(∫ k in (0:ℝ)..2*Real.pi, walkAngularBandwidth f k) = target ∧
    Tendsto (walkAngularBandwidth f) (𝓝[≠] (0:ℝ)) (𝓝 (bandwidth f)) ∧
    Tendsto (walkAngularBandwidth f) (𝓝[≠] Real.pi) (𝓝 (bandwidth f)) := by
  -- Appendix B, proof of Corollary 3.6, Step 1: angular coarea and Tonelli.
  have hco (k : ℝ) (hk : Real.sin k ≠ 0) :
      walkAngularBandwidth f k = ProveResults.integratedScan f k := by
    rw [ProveResults.integratedScan_interval]
    exact ProveResults.angular_band_coarea f k hk
  have hmean : (∫ k, walkAngularBandwidth f k ∂FoldProofs.momentumMeasure) = target := by
    rw [← ProveResults.integratedScan_mean f]
    apply integral_congr_ae
    exact FoldProofs.momentum_running_ae.mono (fun k hk => hco k hk)
  have hnormal : (2*Real.pi)⁻¹*(∫ k in (0:ℝ)..2*Real.pi, walkAngularBandwidth f k) =
      ∫ k, walkAngularBandwidth f k ∂FoldProofs.momentumMeasure := by
    rw [FoldProofs.momentumMeasure, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  -- Step 2: use the precise parity-dependent majorants printed in the proof.
  have hx0 : ∀ᵐ x : ℝ ∂volume.restrict band, x ≠ 0 :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  have hzero : Tendsto (ProveResults.integratedScan f) (𝓝[≠] (0:ℝ))
      (𝓝 (bandwidth f)) := by
    rcases Nat.even_or_odd f.q with he | ho
    · apply ProveResults.integratedScan_tendsto_zero f (fun x => g f x + g f (-x))
        ((ProveResults.density_integrable_open_band f).add
          (ProveResults.reflected_density_integrable f))
      filter_upwards with k
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hx0] with x hx hxne
      rw [Real.norm_eq_abs, abs_of_nonneg (ProveResults.scan_nonnegative f x hx k)]
      exact ProveResults.even_scan_domination f x hx hxne he
        ((extremal_momenta f x ⟨abs_pos.mpr hxne, abs_lt.mpr hx⟩).2 he) k
    · apply ProveResults.integratedScan_tendsto_zero f M
        ProveResults.reference_integrable_open_band
      have hk0 : {k : ℝ | 2*(Real.sin k)^2 < 1} ∈ 𝓝 (0:ℝ) := by
        apply (isOpen_lt (continuous_const.mul (Real.continuous_sin.pow 2)) continuous_const).mem_nhds
        norm_num
      have hkn : ∀ᶠ k : ℝ in 𝓝 (0:ℝ), 2*(Real.sin k)^2 < 1 := hk0
      filter_upwards [hkn.filter_mono nhdsWithin_le_nhds] with k hk
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hx0] with x hx hxne
      rw [Real.norm_eq_abs, abs_of_nonneg (ProveResults.scan_nonnegative f x hx k)]
      exact ProveResults.odd_scan_domination f x hx hxne ho k hk.le
  have hflip : Tendsto (fun k : ℝ => Real.pi-k) (𝓝[≠] Real.pi) (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun k : ℝ => Real.pi-k) := continuous_const.sub continuous_id
      simpa only [sub_self] using
        (hc.continuousAt (x := Real.pi)).tendsto.mono_left
          (show 𝓝[≠] Real.pi ≤ 𝓝 Real.pi from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with k hk
      simpa only [mem_compl_iff, mem_singleton_iff, sub_eq_zero, ne_comm] using hk
  have hpi : Tendsto (ProveResults.integratedScan f) (𝓝[≠] Real.pi)
      (𝓝 (bandwidth f)) := by
    have hh := hzero.comp hflip
    simpa only [Function.comp_def, ProveResults.integratedScan_reflection] using hh
  refine ⟨fun k hk => (hco k hk).trans (ProveResults.integratedScan_interval f k),
    hnormal.trans hmean, ?_, ?_⟩
  · apply hzero.congr'
    filter_upwards [StopProofs.running_punctured 0] with k hk
    exact (hco k hk).symm
  · apply hpi.congr'
    filter_upwards [StopProofs.running_punctured Real.pi] with k hk
    exact (hco k hk).symm

def rateN (f : Flux) : ℕ :=
  ⌊Real.log f.q/(2*Real.log (160*Lambda f))⌋₊
def weightedRate (f : Flux) : ℝ :=
  Real.log (Real.exp 1*rateN f)/rateN f
def integralRate (f : Flux) : ℝ :=
  Real.log (Real.exp 1*rateN f)/(rateN f:ℝ)^2

/-- Proposition 9.1: absolute constants, all N≥2, and uniformity in all windows. -/
theorem whole_band_rates :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Flux, 2 ≤ rateN f →
      weightedError f ≤ C*weightedRate f ∧
      (∫ x in (-1:ℝ)..1, |g f x-M x|) ≤ C*integralRate f ∧
      (∀ a b : ℝ, -1 ≤ a → a ≤ b → b ≤ 1 →
        |windowLength f a b-4*(∫ x in a..b, M x)| ≤ C*integralRate f) := by
  -- Proposition 9.1, Steps 1–3: positive holomorphic functions on the
  -- level disk, Cauchy coefficients from the central Taylor-cost bound,
  -- positive radial densities and the truncated Poisson intensity.
  -- Steps 4–5: logarithmic reference bound, the paired tip propagation
  -- (2.6), and the two-region integral with the disk Jacobian (9.5).
  obtain ⟨C,hC,hM⟩ := ProveResults.disk_reference_log
  have hA := ProveResults.rateInteriorConstant_pos
  let K := 4*ProveResults.rateInteriorConstant*(C+1)+6*C
  let J := 8*ProveResults.rateInteriorConstant*(C+1)+8*K
  have hK : 0 < K := by dsimp [K]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨K+4*J+1,by positivity,?_⟩
  intro f hN
  have hn : 0 < (rateN f:ℝ) := by exact_mod_cast (show 0 < rateN f by omega)
  have hL := ProveResults.rateLog_one_le (rateN f) (by omega)
  have hLp : 0 < ProveResults.rateLog (rateN f) := by linarith
  have hlog : Real.log (Real.exp 1*rateN f) = ProveResults.rateLog (rateN f) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hn.ne', Real.log_exp]
    rfl
  have hw := ProveResults.rate_weighted_supremum C hC hM f (rateN f) hN
    (show rateN f ≤ ⌊Real.log f.q/(2*Real.log (160*Lambda f))⌋₊ from le_rfl)
  have hi := ProveResults.rate_integral_estimate C hC hM f (rateN f) hN
    (show rateN f ≤ ⌊Real.log f.q/(2*Real.log (160*Lambda f))⌋₊ from le_rfl)
  change weightedError f ≤ K*ProveResults.rateLog (rateN f)/(rateN f:ℝ) at hw
  change (∫ x in (-1:ℝ)..1, |g f x-M x|) ≤ J*ProveResults.rateLog (rateN f)/(rateN f:ℝ)^2 at hi
  have hwr : 0 ≤ weightedRate f := by unfold weightedRate; rw [hlog]; positivity
  have hir : 0 ≤ integralRate f := by unfold integralRate; rw [hlog]; positivity
  have hw' : weightedError f ≤ K*weightedRate f := by
    simpa only [weightedRate, hlog, mul_div_assoc] using hw
  have hi' : (∫ x in (-1:ℝ)..1, |g f x-M x|) ≤ J*integralRate f := by
    simpa only [integralRate, hlog, mul_div_assoc] using hi
  refine ⟨hw'.trans (mul_le_mul_of_nonneg_right (by linarith) hwr),
    hi'.trans (mul_le_mul_of_nonneg_right (by linarith) hir),?_⟩
  intro a b ha hab hb
  rw [window_coarea f a b ha hab hb]
  calc
    _ ≤ 4*(∫ x in (-1:ℝ)..1, |g f x-M x|) :=
      ProveResults.rate_window_integral_bound f a b ha hab hb
    _ ≤ 4*(J*integralRate f) := mul_le_mul_of_nonneg_left hi' (by norm_num)
    _ ≤ (K+4*J+1)*integralRate f := by nlinarith

/-- Proposition 9.1, the uniform asymptotic bandwidth rate. -/
theorem bandwidth_rate : UniformOrder (fun f => bandwidth f-target)
    (fun f => (Real.log (Real.log f.q))^3/(Real.log f.q)^2) := by
  -- Proposition 9.1, final paragraph of Step 5: specialize the window
  -- estimate to the whole band, then substitute the logarithmic scale of N.
  obtain ⟨C, hC, hrate⟩ := whole_band_rates
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.mp ProveResults.eventual_rate_floor_scale
  refine ⟨128*C, by positivity, Q, ?_⟩
  intro f hf
  have hscale := hQ f.q hf
  change 2 ≤ rateN f ∧ integralRate f ≤
    128*(Real.log (Real.log f.q))^3/(Real.log f.q)^2 at hscale
  have hw := (hrate f hscale.1).2.2 (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  rw [window_coarea f (-1) 1 (by norm_num) (by norm_num) (by norm_num),
    ← bandwidth_density f, reference_band_integral] at hw
  calc
    |bandwidth f-target| ≤ C*integralRate f := hw
    _ ≤ C*(128*(Real.log (Real.log f.q))^3/(Real.log f.q)^2) :=
      mul_le_mul_of_nonneg_left hscale.2 hC.le
    _ = (128*C)*((Real.log (Real.log f.q))^3/(Real.log f.q)^2) := by ring

/-- Corollary 9.6(i), proof: take the inner endpoint limit in the
weighted-error bound, using the vanishing weighted reference profile. -/
lemma tip_mass_le_weighted (f : Flux) (s : ℝ) (hs : s = -1 ∨ s = 1) :
    (fold f {s}).toReal ≤ weightedError f/2 := by
  have hclosure : s ∈ closure band := by
    rw [band, closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
    rcases hs with rfl | rfl <;> constructor <;> norm_num
  letI : NeBot (𝓝[band] s) := mem_closure_iff_nhdsWithin_neBot.mp hclosure
  have hg := (touching_endpoint_masses f s hs).2.2.1
  have hm : Tendsto (fun x => Real.sqrt (1-x^2)*M x) (𝓝[band] s) (𝓝 0) := by
    rcases hs with rfl | rfl
    · exact reference_basic_facts.2.2.2.2.2.mono_left
        (nhdsWithin_mono _ (fun x hx => hx.1))
    · exact reference_basic_facts.2.2.2.2.1.mono_left
        (nhdsWithin_mono _ (fun x hx => hx.2))
  have hlim := hg.sub hm
  have hbound : 2*(fold f {s}).toReal ≤ weightedError f := by
    apply le_of_tendsto (by simpa only [sub_zero] using hlim)
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hh : |Real.sqrt (1-x^2)*error f x| ≤ weightedError f :=
      le_csSup (weighted_error_bounded f) ⟨x, hx, rfl⟩
    have he : weightedHeight f x-Real.sqrt (1-x^2)*M x =
        Real.sqrt (1-x^2)*error f x := by dsimp [weightedHeight, error]; ring
    rw [he]
    exact (le_abs_self _).trans hh
  linarith

/-- Corollary 9.6(i): the limit and rate at each tip
separately, uniformly in the reduced numerator. -/
theorem vanishing_tip_masses :
    ∀ s : ℝ, (s = -1 ∨ s = 1) →
      UniformlyTendsToZero (fun f => (fold f {s}).toReal) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ f : Flux, 2 ≤ rateN f →
        (fold f {s}).toReal ≤ C*weightedRate f := by
  -- Corollary 9.6(i): the same inequality supplies the qualitative
  -- limit from Theorem 1.1 and the rate from Proposition 9.1.
  intro s hs
  have hb (f : Flux) : (fold f {s}).toReal ≤ weightedError f :=
    (tip_mass_le_weighted f s hs).trans (by linarith [weightedError_nonneg f])
  constructor
  · intro ε hε
    obtain ⟨Q, hQ⟩ := density_theorem.convergence.weighted ε hε
    refine ⟨Q, fun f hf => ?_⟩
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact (hb f).trans_lt ((le_abs_self _).trans_lt (hQ f hf))
  · obtain ⟨C, hC, hrate⟩ := whole_band_rates
    exact ⟨C, hC, fun f hf => (hb f).trans (hrate f hf).1⟩

def stoppedPhaseSum {f : Flux} {t : ℝ} (C : IncreasingBranches f t) (k : ℝ) : ℝ :=
  ∑ j, (deriv (C.z j) k/(Complex.I*C.z j k)).re

lemma stoppedPhaseSum_transport {f : Flux} {t s : ℝ} (h : t = s)
    (C : IncreasingBranches f t) (k : ℝ) :
    stoppedPhaseSum (h ▸ C) k = stoppedPhaseSum C k := by
  -- The Appendix B readout depends on the branches themselves;
  -- rewriting an equal level does not change that readout.
  cases h
  rfl

def signedEnergySum (f : Flux) (x : ℝ) : ℝ :=
  ∑ E ∈ levelRoots f x, realSign ((P f).derivative.eval E)*E

/-- Corollary B.1: the derivative sign is locally constant on a simple branch. -/
lemma realSign_eventually {a : ℝ → ℝ} {x : ℝ} (ha : ContinuousAt a x)
    (hx : a x ≠ 0) : ∀ᶠ y in 𝓝 x, realSign (a y) = realSign (a x) := by
  rcases hx.lt_or_gt with hn | hp
  · filter_upwards [ha.eventually_lt_const hn] with y hy
    simp [realSign, not_lt.mpr hn.le, not_lt.mpr hy.le, hn, hy]
  · filter_upwards [ha.eventually_const_lt hp] with y hy
    simp [realSign, hp, hy]

/-- Appendix B.1: differentiate the signed energies along local inverse
branches. The signs are constant on each simple branch. -/
lemma signedEnergySum_hasDerivAt (f : Flux) (x : ℝ) (hx : x ∈ band) :
    HasDerivAt (signedEnergySum f) (4/(f.q:ℝ)*g f x) x := by
  classical
  have hreg := (prop1_simple_roots f x hx).2
  obtain ⟨b, hb, hba, hnear⟩ := energy_regular_branches f (prop1_polynomial f).2.1 x
    (fun E hE => (hreg E hE).2)
  have hd (i : levelRoots f x) : HasDerivAt (b i)
      (4/(P f).derivative.eval i.val) x := by
    have hlevel : (fun y => (P f).eval (b i y)) =ᶠ[𝓝 x] (fun y => 4*y) :=
      hnear.mono (fun y hy => hy.1 i)
    have hp := ((P f).hasDerivAt (b i x)).comp x (hba i).differentiableAt.hasDerivAt
    have hfour : HasDerivAt (fun y : ℝ => 4*y) 4 x := by
      simpa using (hasDerivAt_id x).const_mul (4:ℝ)
    have he := (hp.congr_of_eventuallyEq hlevel.symm).unique hfour
    rw [hb i] at he
    have he' : deriv (b i) x = 4/(P f).derivative.eval i.val :=
      (eq_div_iff (hreg i.val i.property).2).mpr (by nlinarith)
    simpa only [he'] using (hba i).differentiableAt.hasDerivAt
  have hsign (i : levelRoots f x) : ∀ᶠ y in 𝓝 x,
      realSign ((P f).derivative.eval (b i y)) = realSign ((P f).derivative.eval i.val) := by
    have hc := (P f).derivative.continuous.continuousAt.comp (hba i).continuousAt
    have hn : (P f).derivative.eval (b i x) ≠ 0 := by rw [hb i]; exact (hreg _ i.property).2
    simpa only [Function.comp_apply, hb i] using realSign_eventually hc hn
  have heq : signedEnergySum f =ᶠ[𝓝 x]
      (fun y => ∑ i : levelRoots f x, realSign ((P f).derivative.eval i.val)*b i y) := by
    filter_upwards [hnear, eventually_all.mpr hsign] with y hy hs
    dsimp [signedEnergySum]
    rw [hy.2.2, Finset.sum_image (by intro i _ j _ hij; exact hy.2.1 hij)]
    exact Finset.sum_congr rfl (fun i _ => by rw [hs i])
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hd i).const_mul (realSign ((P f).derivative.eval i.val)))
  have hterm (i : levelRoots f x) :
      realSign ((P f).derivative.eval i.val)*(4/(P f).derivative.eval i.val) =
        (4/(f.q:ℝ))*rootWeight f i.val := by
    have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
    have hn := (hreg i.val i.property).2
    rcases hn.lt_or_gt with hn | hp
    · simp only [realSign, not_lt.mpr hn.le, hn, if_false, if_true,
        rootWeight, abs_of_neg hn]
      field_simp [hq, hn.ne]
      <;> ring
    · simp only [realSign, hp, if_true, rootWeight, abs_of_pos hp]
      field_simp [hq, hp.ne'] <;> ring
  have hcoeff : (∑ i : levelRoots f x,
      realSign ((P f).derivative.eval i.val)*(4/(P f).derivative.eval i.val)) =
      (4/(f.q:ℝ))*g f x := by
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    simp [g, Finset.sum_coe_sort, Finset.sum_attach]
  rw [hcoeff] at hsum
  exact hsum.congr_of_eventuallyEq heq

/-- Appendix B.1: integrate d(Σ ς_b E_b)/dx = 4g/q. -/
lemma window_signed_energies (f : Flux) (a b : ℝ)
    (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    windowLength f a b = (f.q:ℝ)*(signedEnergySum f b-signedEnergySum f a) := by
  have hsub : Icc a b ⊆ band := fun x hx => ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
  have hi : IntervalIntegrable (g f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((show IntegrableOn (g f) closedBand volume from density_integrable_band f).mono_set (fun x hx => ⟨(hsub hx).1.le, (hsub hx).2.le⟩))
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (f := signedEnergySum f)
    (f' := fun x => 4/(f.q:ℝ)*g f x)
    (fun x hx => signedEnergySum_hasDerivAt f x (hsub (by simpa [uIcc_of_le hab] using hx)))
    (hi.const_mul _)
  rw [intervalIntegral.integral_const_mul] at hh
  rw [window_coarea f a b ha.le hab hb.le]
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  calc
    4*(∫ x in a..b, g f x) =
        (f.q:ℝ)*(4/(f.q:ℝ)*(∫ x in a..b, g f x)) := by
      field_simp [hq] <;> ring
    _ = _ := by rw [hh]

/-- Appendix B.1: the stopped slope sum is independent of how the
complete increasing branches have been enumerated. -/
lemma stopped_sum_signed {f : Flux} {t : ℝ} (C : IncreasingBranches f t)
    (y k : ℝ) (hy : y ∈ band) (A : ℂ) (hA : A ≠ 0)
    (hread : ∀ E : ℝ, (P f).eval E = 4*y → ∃ j : Fin f.q,
      deriv (C.z j) k = A*(E:ℂ) ∧
      (deriv (C.z j) k/(Complex.I*C.z j k)).re =
        -realSign ((P f).derivative.eval E)*E/4) :
    stoppedPhaseSum C k = -signedEnergySum f y/4 := by
  classical
  choose j hj using (fun E : levelRoots f y => hread E.val ((mem_levelRoots_iff f y _).mp E.property))
  have hinj : Function.Injective j := by
    intro E F he
    apply Subtype.ext
    apply Complex.ofReal_injective
    apply mul_left_cancel₀ hA
    have hEF : deriv (C.z (j E)) k = A*(F.val:ℂ) := by
      rw [he]
      exact (hj F).1
    exact (hj E).1.symm.trans hEF
  have hcard : Fintype.card (levelRoots f y) = Fintype.card (Fin f.q) := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using (prop1_simple_roots f y hy).1
  let e : (levelRoots f y) ≃ Fin f.q :=
    Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card j).mpr ⟨hinj, hcard⟩)
  have he := e.sum_comp (fun j : Fin f.q => (deriv (C.z j) k/(Complex.I*C.z j k)).re)
  rw [stoppedPhaseSum, ← he]
  change (∑ E : levelRoots f y, (deriv (C.z (j E)) k/(Complex.I*C.z (j E) k)).re) = _
  simp_rw [(hj _).2, neg_mul]
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  congr 2
  simp [signedEnergySum, Finset.sum_coe_sort, Finset.sum_attach]
  exact Finset.sum_attach (levelRoots f y)
    (fun E : ℝ => realSign ((P f).derivative.eval E)*E)

/-- Corollary B.1: the actual stopped first-order eigenphase slopes of ANY
complete enumeration of increasing branches at x and at zero. -/
theorem half_window_slopes (f : Flux) (x : ℝ) (hx : 0 < x ∧ x < 1)
    (Cx : IncreasingBranches f (4*x)) (C₀ : IncreasingBranches f 0) :
    windowLength f 0 x = -4*f.q*(stoppedPhaseSum Cx 0-stoppedPhaseSum C₀ 0) ∧
    windowLength f (-x) 0 =
      4*f.q*(stoppedPhaseSum Cx Real.pi-stoppedPhaseSum C₀ Real.pi) := by
  -- Corollary B.1: insert the stopped signed-energy formulas from
  -- Proposition 3.1 and integrate the monotone signed inverse energies.
  have hxb : x ∈ band := ⟨by linarith [hx.1], hx.2⟩
  have hzero : (0:ℝ) ∈ band := by constructor <;> norm_num
  have hz (y : ℝ) (hy : y ∈ band) (C : IncreasingBranches f (4*y)) :
      stoppedPhaseSum C 0 = -signedEnergySum f y/4 := by
    apply stopped_sum_signed C y 0 hy (1/4) (by norm_num)
    intro E hE
    obtain ⟨j, hj, _⟩ := (stopped_increasing_slopes f y (abs_lt.mpr hy) C).1 E hE
    exact ⟨j, by simpa [div_eq_mul_inv, mul_comm] using hj.1, hj.2.2⟩
  have hp (y : ℝ) (hy : y ∈ band) (C : IncreasingBranches f (4*y)) :
      stoppedPhaseSum C Real.pi = -signedEnergySum f (-y)/4 := by
    have hδ : reciprocityPhase f ≠ 0 := by unfold reciprocityPhase phase; exact Complex.exp_ne_zero _
    apply stopped_sum_signed C (-y) Real.pi ⟨by linarith [hy.2], by linarith [hy.1]⟩
      (-reciprocityPhase f/4) (div_ne_zero (neg_ne_zero.mpr hδ) (by norm_num))
    intro E hE
    have hE' : (P f).eval E = -4*y := by nlinarith [hE]
    obtain ⟨j, hj, _⟩ := (stopped_increasing_slopes f y (abs_lt.mpr hy) C).2 E hE'
    exact ⟨j, by simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hj.1, hj.2.2⟩
  have hz₀ : stoppedPhaseSum C₀ 0 = -signedEnergySum f 0/4 := by
    have h00 : (0:ℝ) = 4*0 := by norm_num
    have hh := hz 0 hzero (h00 ▸ C₀)
    rwa [stoppedPhaseSum_transport] at hh
  have hp₀ : stoppedPhaseSum C₀ Real.pi = -signedEnergySum f 0/4 := by
    have h00 : (0:ℝ) = 4*0 := by norm_num
    have hh := hp 0 hzero (h00 ▸ C₀)
    rw [stoppedPhaseSum_transport, neg_zero] at hh
    exact hh
  constructor
  · rw [window_signed_energies f 0 x (by norm_num) hx.1.le hx.2, hz x hxb Cx, hz₀]
    ring
  · rw [window_signed_energies f (-x) 0 (by linarith [hx.2]) (by linarith [hx.1]) (by norm_num),
      hp x hxb Cx, hp₀]
    ring

def positiveCylinderRegion (f : Flux) (t₀ : ℝ) : Set (ℝ × ℝ) :=
  {a | a.2 ∈ Ioc 0 (2*Real.pi) ∧ ‖D f (Real.exp a.1) (phase a.2)‖ ≤ t₀}
def positiveCylinderArea (f : Flux) (t₀ : ℝ) : ℝ :=
  (volume (positiveCylinderRegion f t₀)).toReal

/-- Proposition B.2: the positive-u cylinder, including t₀=0,4. -/
theorem area_between_levels (f : Flux) (t₀ : ℝ) (ht : 0 ≤ t₀ ∧ t₀ ≤ 4) :
    volume (positiveCylinderRegion f t₀) ≠ ⊤ ∧
    ((f.q:ℝ)*positiveCylinderArea f t₀:ℂ) =
      (Real.pi/2:ℂ)*(∫ t in (-t₀)..t₀, B f 0 t) ∧
    (f.q:ℝ)*positiveCylinderArea f t₀ = 2*(∫ t in (0:ℝ)..t₀, K (t/4)) ∧
    (f.q:ℝ)*positiveCylinderArea f 4 = 16*catalan := by
  -- Proposition B.2: angular coarea and Tonelli, dy = -dk/sin(k),
  -- equality of the two u signs, the exact mean, and the Catalan integral.
  have hA := ProveResults.cylinderArea_reference f t₀ ht
  refine ⟨hA.1, ?_, ?_, ?_⟩
  · change (f.q:ℂ)*((ProveResults.cylinderStripVolume f t₀).toReal:ℂ) = _
    have he := congrArg Complex.ofReal hA.2
    push_cast at he
    rw [ProveResults.mean_level_integral f t₀ ht, he]
    push_cast
    ring
  · exact ProveResults.cylinderArea_elliptic f t₀ ht
  · exact ProveResults.cylinderArea_total f

abbrev MomentumCircle := AddCircle (2*Real.pi)
def circleScan (f : Flux) (x : ℝ) (k : MomentumCircle) : ℝ :=
  R f (Quotient.out k) (4*x)
def uniformMomentum : Measure MomentumCircle :=
  Measure.map (fun k : ℝ => (k : MomentumCircle)) wrapProbability

def circleCosine (n : ℕ) (k : MomentumCircle) : ℝ :=
  Real.cos ((n:ℝ)*Quotient.out k)
def samplingCosineMoment (ν : Measure MomentumCircle) (n : ℕ) : ℝ :=
  ∫ k, circleCosine n k ∂ν

/-- Proposition B.4: a fixed level-independent Borel
probability gives the exact scan mean near zero iff all the indicated cosine
moments vanish. No reflection invariance is assumed in the characterisation. -/
theorem scan_sampling_characterisation (f : Flux) (ν : Measure MomentumCircle)
    (hν : IsProbabilityMeasure ν) :
    ((∀ᶠ x in 𝓝 (0:ℝ), (∫ k, circleScan f x k ∂ν) = M x) ↔
      (Even f.q → ∀ n : ℕ, 1 ≤ n → samplingCosineMoment ν n = 0) ∧
      (Odd f.q → ∀ n : ℕ, 1 ≤ n → samplingCosineMoment ν (2*n) = 0)) := by
  -- Proposition B.4: integrate the cosine series. Taylor coefficient
  -- extraction is justified by the compact representative interval and
  -- differentiation under its fixed measure; (8.4) makes each degree finite.
  letI : IsProbabilityMeasure ν := hν
  have hband : ∀ᶠ x : ℝ in 𝓝 0, x ∈ band :=
    isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ band by constructor <;> norm_num)
  constructor
  · intro hlocal
    have heq : (fun x : ℝ => ∫ k, (R f k (4*x):ℂ) ∂ProveResults.samplingLift ν) =ᶠ[𝓝 0]
        (fun x => (M x:ℂ)) := by
      filter_upwards [hlocal, hband] with x hx hxb
      rw [ProveResults.lifted_scan_average ν f x hxb]
      rw [integral_complex_ofReal]
      exact congrArg Complex.ofReal hx
    constructor
    · intro hq n hn
      have hm := ProveResults.sampling_necessity_even (ProveResults.samplingLift ν)
        0 (2*Real.pi) (ProveResults.samplingLift_supported ν) f hq heq n hn
      rw [ProveResults.samplingLift_cosineMoment] at hm
      exact hm
    · intro hq n hn
      have hm := ProveResults.sampling_necessity_odd (ProveResults.samplingLift ν)
        0 (2*Real.pi) (ProveResults.samplingLift_supported ν) f hq heq n hn
      rw [ProveResults.samplingLift_cosineMoment] at hm
      exact hm
  · rintro ⟨he,ho⟩
    filter_upwards [hband] with x hx
    have ht : |4*x| < 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith [abs_lt.mpr hx]
    apply ProveResults.sampling_sufficiency ν f x hx (full_fourier_inversion f (4*x) ht).1
    intro n hn
    rcases Nat.even_or_odd f.q with hq | hq
    · left
      rw [ProveResults.samplingLift_cosineMoment]
      exact he hq n hn
    · rcases Nat.even_or_odd n with hne | hno
      · left
        obtain ⟨m,hm⟩ := hne
        have hnm : n = 2*m := by omega
        rw [hnm, ProveResults.samplingLift_cosineMoment]
        exact ho hq m (by omega)
      · right
        apply MainSteps.odd_layers f hq n _ (4*x) ht
        exact_mod_cast hno

/-- Proposition B.4, uniqueness consequence: reflection
in -k suffices at even q; the additional reflection in π-k is needed at odd q. -/
theorem unique_uniform_sampling (f : Flux) (ν : Measure MomentumCircle)
    (hν : IsProbabilityMeasure ν)
    (hneg : Measure.map (fun k : MomentumCircle => -k) ν = ν)
    (hflip : Odd f.q →
      Measure.map (fun k : MomentumCircle => (Real.pi:MomentumCircle)-k) ν = ν) :
    ((∀ᶠ x in 𝓝 (0:ℝ), (∫ k, circleScan f x k ∂ν) = M x) ↔
      ν = uniformMomentum) := by
  -- Proposition B.4, last paragraph: the moment criterion comes first;
  -- the reflections are used only to eliminate the remaining moments.
  letI : IsProbabilityMeasure ν := hν
  have hc := scan_sampling_characterisation f ν hν
  have hu : uniformMomentum = AddCircle.haarAddCircle :=
    ProveResults.uniform_eq_haar
  constructor
  · intro hs
    obtain ⟨he, ho⟩ := hc.mp hs
    rw [hu]
    apply ProveResults.uniform_of_cosines ν hneg
    intro n hn
    rcases Nat.even_or_odd f.q with hq | hq
    · exact he hq n hn
    · rcases Nat.even_or_odd n with hne | hno
      · obtain ⟨m, hm⟩ := hne
        have hn' : n = 2*m := by omega
        rw [hn']
        exact ho hq m (by omega)
      · exact ProveResults.odd_cosine_moment_zero ν (hflip hq) n hno
  · intro hs
    apply hc.mpr
    have hcos (n : ℕ) (hn : 1 ≤ n) : samplingCosineMoment ν n = 0 := by
      rw [hs, hu]
      exact ProveResults.haar_cosine n hn
    exact ⟨fun _ n hn => hcos n hn, fun _ n hn => hcos (2*n) (by omega)⟩

def cosineBiasedMomentum (ε : ℝ) : Measure MomentumCircle :=
  uniformMomentum.withDensity (fun k => ENNReal.ofReal (1+ε*circleCosine 1 k))

/-- The example following Proposition B.4: the cosine-biased
law has the exact scan average for every odd q, but fails locally for every
even q, where its nonzero discrepancy is already detected at degree one. -/
theorem cosine_biased_sampling (ε : ℝ) (hε : 0 < ε ∧ ε < 1) :
    IsProbabilityMeasure (cosineBiasedMomentum ε) ∧
    Measure.map (fun k : MomentumCircle => -k) (cosineBiasedMomentum ε) =
      cosineBiasedMomentum ε ∧
    samplingCosineMoment (cosineBiasedMomentum ε) 1 = ε/2 ∧
    (∀ n : ℕ, 2 ≤ n → samplingCosineMoment (cosineBiasedMomentum ε) n = 0) ∧
    (∀ f : Flux, Odd f.q → ∀ x ∈ band,
      (∫ k, circleScan f x k ∂cosineBiasedMomentum ε) = M x) ∧
    (∀ f : Flux, Even f.q →
      (¬(∀ᶠ x in 𝓝 (0:ℝ),
        (∫ k, circleScan f x k ∂cosineBiasedMomentum ε) = M x)) ∧
      HasDerivAt (fun x : ℝ =>
        (∫ k, circleScan f x k ∂cosineBiasedMomentum ε)-M x)
        (ε*chi f/(2*f.q)) 0) := by
  -- Example after Proposition B.4: cosine orthogonality leaves only ν̂₁;
  -- odd q has no first harmonic, and even q is detected by B_{1,1}.
  have hb : cosineBiasedMomentum ε = ProveResults.biasMeasure ε := by
    unfold cosineBiasedMomentum uniformMomentum
    rw [ProveResults.uniform_eq_haar]
    simp only [circleCosine, Nat.cast_one, one_mul,
      ProveResults.biasMeasure, ProveResults.biasWeight]
  have hp : IsProbabilityMeasure (cosineBiasedMomentum ε) := by
    rw [hb]
    exact ProveResults.bias_probability ε hε
  have hfirst : samplingCosineMoment (cosineBiasedMomentum ε) 1 = ε/2 := by
    simpa only [hb, samplingCosineMoment, circleCosine, Nat.cast_one, one_mul] using
      ProveResults.bias_cosine_first ε hε
  refine ⟨hp, ?_, hfirst, ?_, ?_, ?_⟩
  · rw [hb]
    exact ProveResults.bias_reflection ε hε
  · intro n hn
    simpa only [hb, samplingCosineMoment, circleCosine] using
      ProveResults.bias_cosine_higher ε hε n hn
  · intro f hq x hx
    have hi := ProveResults.scan_bias_identity ε hε f x hx
    have ht : |4*x| < 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
      nlinarith [abs_lt.mpr hx]
    rw [MainSteps.odd_layers f hq 1 (by norm_num) (4*x) ht] at hi
    simpa only [hb, circleScan, Complex.zero_re, mul_zero, sub_eq_zero] using hi
  · intro f hq
    constructor
    · intro hs
      have hm := ((scan_sampling_characterisation f (cosineBiasedMomentum ε) hp).mp hs).1 hq
        1 (by norm_num)
      rw [hfirst] at hm
      linarith [hε.1]
    · have he : (fun x : ℝ =>
          (∫ k, circleScan f x k ∂cosineBiasedMomentum ε)-M x) =ᶠ[𝓝 0]
          (fun x => ε*(B f 1 (4*x)).re) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ band by
          constructor <;> norm_num)] with x hx
        simpa only [hb, circleScan] using ProveResults.scan_bias_identity ε hε f x hx
      convert ((ProveResults.first_layer_derivative f).const_mul ε).congr_of_eventuallyEq
        he using 1 <;> ring

end Preprint
end HarperSquare



