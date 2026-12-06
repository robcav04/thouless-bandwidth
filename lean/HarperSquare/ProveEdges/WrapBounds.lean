import HarperSquare.ProveEdges.BandMotion
import HarperSquare.ProveEdges.PeriodOne
import HarperSquare.Supplement

noncomputable section
open scoped Topology
open Set Filter MeasureTheory
namespace HarperSquare.ProveEdges

lemma wrap_interval_motion (f : Flux) (hq : 1 < f.q) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    4*(∫ x in (Real.cos b)..Real.cos a, g f x) ≤
      2*f.q*(2*Real.sin (Real.pi/(2*f.q)))*‖phase b-phase a‖ := by
  rw [density_wrap_motion f hq a b ha hab hb]
  have hh := mul_le_mul_of_nonneg_left (orderedEnergy_motion f hq a b) (Nat.cast_nonneg f.q : (0:ℝ) ≤ f.q)
  rw [first_bond_norm] at hh
  nlinarith

/-- Proposition 9.5's free one-site case. -/
lemma wrap_interval_one (f : Flux) (hq : f.q = 1) (hg : ∀ x : ℝ, g f x = 1)
    (a b : ℝ) :
    4*(∫ x in (Real.cos b)..Real.cos a, g f x) ≤
      2*f.q*(2*Real.sin (Real.pi/(2*f.q)))*‖phase b-phase a‖ := by
  have hre (t : ℝ) : (phase t).re = Real.cos t := by
    rw [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hh := Complex.abs_re_le_norm (phase b-phase a)
  simp only [Complex.sub_re, hre] at hh
  have hc : Real.cos a-Real.cos b ≤ ‖phase b-phase a‖ := by
    have hl := neg_le_abs (Real.cos b-Real.cos a)
    linarith
  simp only [hq, Nat.cast_one, mul_one, hg, intervalIntegral.integral_const,
    smul_eq_mul, sub_mul, one_mul, mul_one]
  norm_num only [mul_one, Real.sin_pi_div_two]
  nlinarith

/-- Proposition 9.5, last paragraph: differentiate the interval bound
from the right, then use x=cos γ to recover the weighted density. -/
lemma weighted_bound_of_wrap (f : Flux) (H : ℝ) (hH : 0 ≤ H)
    (hwrap : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ Real.pi →
      4*(∫ x in (Real.cos b)..Real.cos a, g f x) ≤
        2*f.q*H*‖phase b-phase a‖) :
    ∀ x ∈ band, weightedHeight f x ≤ f.q*H/2 := by
  intro x hx
  let γ := Real.arccos x
  have hγ : γ ∈ Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr hx.2, Real.arccos_lt_pi.mpr hx.1⟩
  have hcos : Real.cos γ = x := Real.cos_arccos hx.1.le hx.2.le
  let J : ℝ → ℝ := fun t => 4*(∫ y in (Real.cos t)..Real.cos γ, g f y)
  have hi : HasDerivAt (fun z => ∫ y in z..Real.cos γ, g f y)
      (-g f (Real.cos γ)) (Real.cos γ) :=
    intervalIntegral.integral_hasDerivAt_left IntervalIntegrable.refl
      (density_measurable f (prop1_polynomial f).2.1).stronglyMeasurable.stronglyMeasurableAtFilter
      (density_analytic f _ (cosine_mem_band γ hγ)).continuousAt
  have hd : HasDerivAt J (4*Real.sin γ*g f (Real.cos γ)) γ := by
    convert (hi.comp γ (Real.hasDerivAt_cos γ)).const_mul (4:ℝ) using 1
    · funext t
      dsimp [J, Function.comp_def]
    · ring
  have hs : ∀ᶠ t in 𝓝[>] γ, J t-J γ ≤ (2*f.q*H)*(t-γ) := by
    filter_upwards [self_mem_nhdsWithin,
      (show Iio Real.pi ∈ 𝓝[>] γ from nhdsWithin_le_nhds (Iio_mem_nhds hγ.2))]
      with t ht htπ
    have hh := hwrap γ t hγ.1.le ht htπ.le
    have hc := phase_chord_le t γ
    rw [abs_of_pos (sub_pos.mpr ht)] at hc
    have hmul := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 2*f.q*H)
    simp only [J, intervalIntegral.integral_same, mul_zero, sub_zero]
    exact hh.trans hmul
  have hb := deriv_le_of_right_secants J γ _ _ hd hs
  have hsin : Real.sin γ = Real.sqrt (1-x^2) := Real.sin_arccos x
  rw [hcos, hsin] at hb
  dsimp [weightedHeight]
  nlinarith

lemma tied_sine_bounds (f : Flux) :
    (f.q:ℝ)*(2*Real.sin (Real.pi/(2*f.q)))/2 ≤ Real.pi/2 ∧
      8*Real.sin (Real.pi/(2*f.q)) < 4*Real.pi/f.q := by
  have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  have ha : 0 < Real.pi/(2*f.q) := div_pos Real.pi_pos (by positivity)
  have he : (f.q:ℝ)*(Real.pi/(2*f.q)) = Real.pi/2 := by field_simp
  have hs := Real.sin_le ha.le
  have hstrict := Real.sin_lt ha
  have hscaled := mul_le_mul_of_nonneg_left hs hq.le
  constructor
  · nlinarith
  · have hscaled' := mul_lt_mul_of_pos_left hstrict hq
    apply (lt_div_iff₀ hq).mpr
    nlinarith

/-- The full wrap interval gives the spectral-length bound, using the
density coarea identity already established in §2. -/
lemma spectral_length_of_wrap (f : Flux) (H : ℝ)
    (hwrap : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ Real.pi →
      4*(∫ x in (Real.cos b)..Real.cos a, g f x) ≤
        2*f.q*H*‖phase b-phase a‖) :
    (spectralLength f).toReal ≤ 4*H := by
  have hh := hwrap 0 Real.pi (by norm_num) Real.pi_pos le_rfl
  simp only [Real.cos_pi, Real.cos_zero, RowProofs.phase_zero, RowProofs.phase_pi] at hh
  norm_num at hh
  rw [← bandwidth_density, bandwidth] at hh
  have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  nlinarith

end HarperSquare.ProveEdges
