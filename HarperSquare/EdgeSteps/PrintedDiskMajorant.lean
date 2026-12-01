import HarperSquare.ProveResults.RateLevel

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Set Filter
namespace HarperSquare.EdgeSteps
open ProveResults

/-- The real-interval identity used before holomorphic continuation in
Proposition 9.1, Step 2: stopped scan minus its momentum mean. -/
lemma real_harmonic_difference (f : Flux) (x : ℝ) (hx : x ∈ band) :
    (g f x:ℂ)-(M x:ℂ) = 2*∑' l : ℕ, B f (l+1:ℕ) (4*x) := by
  have ht : |4*x| < 4 := by rw [abs_mul]; norm_num; nlinarith [abs_lt.mpr hx]
  have hi := (prop7.inversion f (4*x) ht).2
  rw [prop7.zero f x hx,mean_interface.mean f x hx] at hi
  linear_combination hi

/-- Proposition 9.1, Step 2: the Cauchy disk maps into the stated
level disk of radius 1/(79Λ). -/
lemma printed_level_radius (f : Flux) (d : ℂ)
    (hd : ‖d‖ ≤ (160*Lambda f)⁻¹) :
    ‖complexDiskLevel d‖ ≤ (79*Lambda f)⁻¹ := by
  have hL := Lambda_one_le f
  have hLp : 0 < Lambda f := by linarith
  have hsmall : ‖d‖ ≤ (1/160:ℝ) := by
    apply hd.trans
    simpa only [one_div] using one_div_le_one_div_of_le
      (by norm_num : (0:ℝ)<160) (show (160:ℝ) ≤ 160*Lambda f by linarith)
  have hden : (79/80:ℝ) ≤ ‖1+d^2‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (-d^2)
    simp only [norm_one,norm_neg,norm_pow,sub_neg_eq_add] at hh
    nlinarith [norm_nonneg d]
  rw [complexDiskLevel,norm_div,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  apply (div_le_iff₀ (show 0 < ‖1+d^2‖ by linarith)).mpr
  have hm := mul_le_mul_of_nonneg_left hden
    (show 0 ≤ (79*Lambda f)⁻¹ by positivity)
  have he : (79*Lambda f)⁻¹*(79/80:ℝ) = 2*(160*Lambda f)⁻¹ := by field_simp; ring
  rw [he] at hm
  linarith

/-- The two ratios in the double geometric series printed in Step 2. -/
lemma printed_majorant_ratios (f : Flux) (r : ℝ) (hr : 0 ≤ r)
    (hsmall : r ≤ (79*Lambda f)⁻¹) :
    16*Lambda f*r ≤ (16/79:ℝ) ∧
    4*r/(3*(f.q:ℝ)) ≤ 4/(237*(f.q:ℝ)) := by
  have hL := Lambda_one_le f
  have hLp : 0 < Lambda f := by linarith
  have hq : 0 < (f.q:ℝ) := by exact_mod_cast f.q_pos
  constructor
  · have hh := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 16*Lambda f by positivity)
    have he : (16*Lambda f)*(79*Lambda f)⁻¹ = (16/79:ℝ) := by field_simp
    linarith
  · have hr79 : r ≤ (1/79:ℝ) := by
      apply hsmall.trans
      simpa only [one_div] using one_div_le_one_div_of_le
        (by norm_num : (0:ℝ)<79) (show (79:ℝ) ≤ 79*Lambda f by linarith)
    apply (div_le_div_iff₀ (by positivity : 0 < 3*(f.q:ℝ)) (by positivity : 0 < 237*(f.q:ℝ))).mpr
    nlinarith

/-- Re-indexing d=ℓ+n in the coefficient majorant, without replacing
the displacement-dependent factors by a total-degree bound. -/
lemma double_majorant_term (q Λ r : ℝ) (ℓ n : ℕ) :
    2*(4/3:ℝ)^(ℓ+n+2)*(12*Λ)^n/q^ℓ*r^(ℓ+n) =
      (32/9:ℝ)*(4*r/(3*q))^ℓ*(16*Λ*r)^n := by
  rw [show (16:ℝ) = 4*12/3 by norm_num]
  simp only [pow_add,mul_pow,div_pow]
  ring

/-- Step 2's finite slice of the double majorant, with d=ℓ+n. -/
lemma centre_double_majorant (f : Flux) (d : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    |centreError f (d+1)| * r^(d+1) ≤
      (32/9:ℝ)*∑ m ∈ Finset.range (d+1),
        (4*r/(3*(f.q:ℝ)))^(m+1)*(16*Lambda f*r)^(d-m) := by
  have hq : 0 < (f.q:ℝ) := by exact_mod_cast f.q_pos
  have he := congrArg norm
    (centre_layer_sum prop7 mean_interface.mean section7_measurements f (d+1) (by omega))
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_mul,norm_pow] at he
  norm_num at he
  rw [he]
  calc
    _ ≤ (2*(4:ℝ)^(d+1))*(∑ m ∈ Finset.range (d+1),
        ‖layerTaylor f (m+1:ℕ) (d+1)‖)*r^(d+1) := by
      gcongr
      exact norm_sum_le _ _
    _ = ∑ m ∈ Finset.range (d+1),
        (2*(4:ℝ)^(d+1))*‖layerTaylor f (m+1:ℕ) (d+1)‖*r^(d+1) := by
      rw [Finset.mul_sum,Finset.sum_mul]
    _ ≤ ∑ m ∈ Finset.range (d+1),
        (32/9:ℝ)*(4*r/(3*(f.q:ℝ)))^(m+1)*(16*Lambda f*r)^(d-m) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmd : m ≤ d := by have := Finset.mem_range.mp hm; omega
      have hb := section7_measurements.bound f (m+1:ℕ) (d+1) (by
        simpa only [Int.natAbs_natCast] using (show m+1 ≤ d+1 by omega))
      simp only [Int.natAbs_natCast,show d+1-(m+1) = d-m by omega] at hb
      calc
        _ ≤ (2*(4:ℝ)^(d+1))*((4/3:ℝ)^(d+1+2)*(12*Lambda f)^(d-m)/
            (4^(d+1)*(f.q:ℝ)^(m+1)))*r^(d+1) := by gcongr
        _ = 2*(4/3:ℝ)^(d+1+2)*(12*Lambda f)^(d-m)/(f.q:ℝ)^(m+1)*r^(d+1) := by
          field_simp
          <;> ring
        _ = _ := by
          have hdeg : m+1+(d-m) = d+1 := by omega
          simpa only [hdeg,mul_assoc] using double_majorant_term (f.q:ℝ) (Lambda f) r (m+1) (d-m)
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m hm; ring

/-- Proposition 9.1, Step 2: sum the displacement and excess-degree
majorants separately. The convolution below is exactly d=ℓ+n. -/
lemma level_double_geometric_bound (f : Flux) (Υ : ℂ → ℂ)
    (hΥ : AnalyticOnNhd ℂ Υ Preprint.slitPlane)
    (hreal : ∀ x ∈ band, Υ (x:ℂ) = (g f x:ℂ))
    (z : ℂ) (hz : ‖z‖ < 1)
    (hu : 4*‖z‖/(3*(f.q:ℝ)) < 1) (hv : 16*Lambda f*‖z‖ < 1) :
    ‖Υ z-referenceLevel z‖ ≤ (32/9:ℝ) *
      (4*‖z‖/(3*(f.q:ℝ))) /
        ((1-16*Lambda f*‖z‖)*(1-4*‖z‖/(3*(f.q:ℝ)))) := by
  let u := 4*‖z‖/(3*(f.q:ℝ))
  let v := 16*Lambda f*‖z‖
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hv0 : 0 ≤ v := by dsimp [v]; have := Lambda_one_le f; positivity
  have hsu := hasSum_geometric_of_norm_lt_one (by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hu0] using hu : ‖u‖ < 1)
  have hsv := hasSum_geometric_of_norm_lt_one (by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hv0] using hv : ‖v‖ < 1)
  have hsuf := hsu.mul_left u
  have hsum := hasSum_sum_range_mul_of_summable_norm
    (f := fun m : ℕ => u*u^m) (g := fun n : ℕ => v^n)
    (by simpa only [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg hu0] using hsuf.summable)
    (by simpa only [norm_pow,Real.norm_eq_abs,abs_of_nonneg hv0] using hsv.summable)
  rw [hsuf.tsum_eq,hsv.tsum_eq] at hsum
  have hmajor := hsum.mul_left (32/9:ℝ)
  have hA : AnalyticOnNhd ℂ (Υ-referenceLevel) (Metric.ball 0 1) := by
    intro w hw
    have hn : ‖w‖ < 1 := by simpa using hw
    exact (hΥ w (Or.inr ((Complex.abs_re_le_norm w).trans_lt hn))).sub (referenceLevel_analytic w hw)
  have hzero : diskCoefficient (Υ-referenceLevel) 0 = 0 := by
    rw [diskCoefficient]
    simp only [Nat.factorial_zero,Nat.cast_one,inv_one,iteratedDeriv_zero,
      one_mul,Pi.sub_apply]
    have hΥ0 : Υ 0 = (g f 0:ℂ) := by simpa using hreal 0 (by constructor <;> norm_num)
    have hM0 : referenceLevel 0 = (M 0:ℂ) := by simpa using referenceLevel_real 0 (by norm_num)
    rw [hΥ0,hM0,prop1_centre]
    have hm := (Preprint.reference_taylor_coefficients 0).2.2
    have hm0 : M 0 = 1 := by simpa [taylor] using hm
    simp [hm0]
  have hs := disk_hasSum (Υ-referenceLevel) hA z hz
  have hshift : HasSum (fun n : ℕ => diskCoefficient (Υ-referenceLevel) (n+1)*z^(n+1))
      (Υ z-referenceLevel z) := by
    simpa only [Finset.sum_range_one,hzero,zero_mul,add_zero,zero_add,Pi.sub_apply,sub_zero] using
      (hasSum_nat_add_iff' 1).mpr hs
  have hh := hshift.norm_le_of_bounded hmajor (fun n => by
    rw [norm_mul,norm_pow,levelDifference_coefficients f Υ hΥ hreal,
      Complex.norm_real,Real.norm_eq_abs]
    have hb := centre_double_majorant f n ‖z‖ (norm_nonneg z)
    convert hb using 1
    apply congrArg ((32/9:ℝ)*·)
    apply Finset.sum_congr rfl
    intro m hm
    dsimp [u,v]
    rw [pow_succ]
    ring)
  calc
    _ ≤ (32/9:ℝ)*((u*(1-u)⁻¹)*(1-v)⁻¹) := hh
    _ = _ := by
      change (32/9:ℝ)*(u*(1-u)⁻¹*(1-v)⁻¹) = (32/9:ℝ)*u/((1-v)*(1-u))
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

/-- The final inequality of Step 2, with its printed constant 1/q. -/
lemma level_difference_one_div_q (f : Flux) (Υ : ℂ → ℂ)
    (hΥ : AnalyticOnNhd ℂ Υ Preprint.slitPlane)
    (hreal : ∀ x ∈ band, Υ (x:ℂ) = (g f x:ℂ))
    (z : ℂ) (hz : ‖z‖ ≤ (79*Lambda f)⁻¹) :
    ‖Υ z-referenceLevel z‖ ≤ 1/(f.q:ℝ) := by
  let u := 4*‖z‖/(3*(f.q:ℝ))
  let v := 16*Lambda f*‖z‖
  have hq : 0 < (f.q:ℝ) := by exact_mod_cast f.q_pos
  have hq1 : (1:ℝ) ≤ f.q := by exact_mod_cast f.q_pos
  have hL := Lambda_one_le f
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  obtain ⟨hv,hu⟩ := printed_majorant_ratios f ‖z‖ (norm_nonneg _) hz
  have huq : u*(f.q:ℝ) ≤ (4/237:ℝ) := by
    have hh := (le_div_iff₀ (show 0 < 237*(f.q:ℝ) by positivity)).mp hu
    change u*(237*(f.q:ℝ)) ≤ 4 at hh
    linarith
  have hu1 : u ≤ (4/237:ℝ) := by nlinarith
  have hden : (1/2:ℝ) ≤ (1-v)*(1-u) := by
    have hh := mul_le_mul (show (63/79:ℝ) ≤ 1-v by dsimp [v]; linarith)
      (show (233/237:ℝ) ≤ 1-u by linarith) (by norm_num : (0:ℝ) ≤ 233/237)
      (show 0 ≤ 1-v by dsimp [v]; linarith)
    norm_num at hh
    linarith
  have hz1 : ‖z‖ < 1 := by
    have hr : (79*Lambda f)⁻¹ ≤ (1/79:ℝ) := by
      simpa only [one_div] using one_div_le_one_div_of_le
        (by norm_num : (0:ℝ)<79) (show (79:ℝ) ≤ 79*Lambda f by linarith)
    linarith
  have hb := level_double_geometric_bound f Υ hΥ hreal z hz1
    (show u < 1 by linarith) (show v < 1 by dsimp [v]; linarith)
  apply hb.trans
  change (32/9:ℝ)*u/((1-v)*(1-u)) ≤ 1/(f.q:ℝ)
  apply (div_le_div_iff₀ (by linarith : 0 < (1-v)*(1-u)) hq).mpr
  nlinarith

end HarperSquare.EdgeSteps
