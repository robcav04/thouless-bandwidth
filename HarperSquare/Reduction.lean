import HarperSquare.ProveRates.BoundAssembly
import HarperSquare.Parity
import HarperSquare.KernelIntegral
import HarperSquare.ExteriorTools
import HarperSquare.ProveRates.CompactConvergence
import HarperSquare.MainSteps.L1Estimate
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare

/-! Printed conclusions of Theorems 1.1/1.3 and Corollaries 1.2/3.5.
Every convergence quantifier is uniform over reduced numerators. -/
structure CentreConclusions : Prop where
  centre : ∀ f, g f 0 = 1
  coefficient_rate : ∀ d : ℕ, 1 ≤ d → UniformOrder (fun f => centreError f d)
    (fun f => Lambda f^(d-1)/(f.q:ℝ))
  even_rate : ∀ d : ℕ, 1 ≤ d → Even d → UniformOrder (fun f => centreError f d)
    (fun f => Lambda f^(d-2)/(f.q:ℝ)^2)
  odd_pair : ∀ f, Odd f.q →
    (centreError f 1, centreError f 2) = (0,-1/(4*(f.q:ℝ)^2))
  mod_zero_pair : ∀ f, f.q % 4 = 0 →
    (centreError f 1, centreError f 2) = (1/(f.q:ℝ),1/(2*(f.q:ℝ)^2))
  mod_two_pair : ∀ f, f.q % 4 = 2 →
    (centreError f 1, centreError f 2) = (-1/(f.q:ℝ),1/(2*(f.q:ℝ)^2))
  odd_coefficients : ∀ f, Odd f.q → ∀ d : ℕ, Odd d → centreError f d = 0

structure LimitConclusions : Prop where
  weighted : UniformlyTendsToZero weightedError
  l1 : UniformlyTendsToZeroE (fun f => lpError f 1 closedBand)

structure BandwidthTheorem : Prop where
  uniform_limit : UniformlyTendsToZero (fun f => bandwidth f-target)
  odd_strict : ∀ f, Odd f.q → bandwidth f < target
  even_strict : ∀ f, Even f.q → target < bandwidth f

structure DensityTheorem : Prop where
  centre : CentreConclusions
  convergence : LimitConclusions
  comparisons : PointwiseComparisons
  symmetric_sign : ∀ f t₀, 0 < t₀ → t₀ ≤ 4 →
    realSign (sublevelExcess f t₀) = (-1:ℝ)^f.q

/-- The return series supplies the smoothness needed to subtract Taylor
coefficients. Only a fixed neighbourhood of the centre is needed here. -/
lemma reference_analytic_centre : AnalyticAt ℝ M 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ (fun n => (returnCount n:ℝ)/4^n)
  have hs := (reference_returns (1/2) (by constructor <;> norm_num)).summable.norm
  have hp : (1/2:ℝ≥0∞) ≤ p.radius := by
    rw [← show ((1/2:ℝ≥0):ℝ≥0∞) = (1/2:ℝ≥0∞) by norm_num]
    apply p.le_radius_of_summable (r := (1/2:ℝ≥0))
    convert hs using 1
    ext n
    simp [p, FormalMultilinearSeries.ofScalars_norm, norm_div, norm_pow,
      div_pow]
    ring
  have hf : HasFPowerSeriesOnBall M p 0 (1/2) := by
    refine ⟨hp, by norm_num, ?_⟩
    intro y hy
    have hy' : |y| < (1/2:ℝ) := by
      have hy₀ : ENNReal.ofReal |y| < ENNReal.ofReal (1/2:ℝ) := by
        simpa [Metric.mem_eball, edist_dist, Real.norm_eq_abs] using hy
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hy₀
    have hh := reference_returns y (abs_lt.mp (hy'.trans (by norm_num)))
    simp only [zero_add]
    convert hh using 1
    ext n
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_pow]
    ring
  exact hf.analyticAt

lemma taylor_real_cast (h : ℝ → ℝ) (d : ℕ) (hh : ContDiffAt ℝ d h 0) :
    taylor (fun x => (h x:ℂ)) d = ((taylor h d:ℝ):ℂ) := by
  have hi : iteratedDeriv d (fun x => (h x:ℂ)) 0 = ((iteratedDeriv d h 0:ℝ):ℂ) := by
    change (iteratedFDeriv ℝ d (Complex.ofRealCLM ∘ h) 0) (fun _ => 1) = _
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hh le_rfl]
    rfl
  simp only [taylor, hi, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]

lemma iteratedDeriv_dilate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ → F) (c : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t => h (c*t)) x = c^n • iteratedDeriv n h (c*x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun t => h (c*t)) =
      (fun t => c^n • iteratedDeriv n h (c*t)) from funext ih,
      deriv_fun_const_smul_field, deriv_comp_mul_left, iteratedDeriv_succ]
    simp [pow_succ, smul_smul, mul_comm]

lemma taylor_dilate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ → F) (c : ℝ) (n : ℕ) :
    taylor (fun t => h (c*t)) n = c^n • taylor h n := by
  simp only [taylor, iteratedDeriv_dilate, mul_zero, smul_smul]
  rw [mul_comm]

lemma phase_conjugate (a : ℝ) : conj (phase a) = phase (-a) := by
  simp [phase, ← Complex.exp_conj]

lemma layers_negative (stops : StopMeasurements) (f : Flux) (ell : ℤ)
    (t : ℝ) (ht : |t| < 4) : B f (-ell) t = B f ell t := by
  have hc : conj (B f ell t) = B f (-ell) t := by
    simp only [B, map_mul, map_inv₀, map_ofNat, Complex.conj_ofReal,
      ← intervalIntegral.intervalIntegral_conj]
    congr 1
    apply intervalIntegral.integral_congr
    intro k _
    simp [phase_conjugate]
  have hr : conj (B f ell t) = B f ell t := by
    apply Complex.ext <;> simp [stops.real_layers f ell t ht]
  exact hc.symm.trans hr

lemma layerTaylor_negative (stops : StopMeasurements) (f : Flux) (ell : ℤ) (d : ℕ) :
    layerTaylor f (-ell) d = layerTaylor f ell d := by
  have he : B f (-ell) =ᶠ[𝓝 0] B f ell := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-4) 4 by norm_num)] with t ht
    exact layers_negative stops f ell t (abs_lt.mpr ht)
  unfold layerTaylor taylor
  rw [he.iteratedDeriv_eq]

lemma sum_symmetric_layers (F : ℤ → ℂ) (hF : ∀ ell, F (-ell) = F ell) (d : ℕ) :
    (∑ ell ∈ Finset.Icc (-(d:ℤ)) (d:ℤ), F ell) =
      F 0 + 2*∑ ell ∈ Finset.range d, F (ell+1:ℕ) := by
  classical
  induction d with
  | zero => simp
  | succ d ih =>
    have he : Finset.Icc (-(↑(d+1):ℤ)) (↑(d+1):ℤ) =
        insert (-(↑(d+1):ℤ)) (insert (↑(d+1):ℤ) (Finset.Icc (-(d:ℤ)) d)) := by
      ext ell
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h₁ : (↑(d+1):ℤ) ∉ Finset.Icc (-(d:ℤ)) d := by
      simp only [Finset.mem_Icc]; omega
    have h₂ : (-(↑(d+1):ℤ)) ∉ insert (↑(d+1):ℤ) (Finset.Icc (-(d:ℤ)) d) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [he, Finset.sum_insert h₂, Finset.sum_insert h₁, hF, ih, Finset.sum_range_succ]
    ring

lemma mean_taylor_scaled (mean : MeanMeasurement) (f : Flux) (d : ℕ) :
    (4:ℂ)^d*layerTaylor f 0 d = ((taylor M d:ℝ):ℂ) := by
  have he : (fun x => B f 0 (4*x)) =ᶠ[𝓝 0] (fun x => (M x:ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ band by constructor <;> norm_num)] with x hx
    exact mean f x hx
  have ht : taylor (fun x => B f 0 (4*x)) d = taylor (fun x => (M x:ℂ)) d := by
    unfold taylor
    rw [he.iteratedDeriv_eq]
  rw [taylor_dilate, taylor_real_cast M d reference_analytic_centre.contDiffAt] at ht
  simpa only [layerTaylor, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_ofNat] using ht

/-- Subtract the mean before summing the finitely many layers at each degree. -/
theorem centre_layer_sum (stops : StopMeasurements) (mean : MeanMeasurement)
    (layers : LayerMeasurements) (f : Flux) (d : ℕ) (hd : 1 ≤ d) :
    (centreError f d : ℂ) = 2*4^d *
      ∑ ell ∈ Finset.range d, layerTaylor f (ell+1 : ℕ) d := by
  have hg : ContDiffAt ℝ d (g f) 0 :=
    (density_analytic f 0 (by constructor <;> norm_num)).contDiffAt
  have hm : ContDiffAt ℝ d M 0 := reference_analytic_centre.contDiffAt
  have ht : (centreError f d:ℂ) = ((taylor (g f) d:ℝ):ℂ)-((taylor M d:ℝ):ℂ) := by
    unfold centreError error taylor
    rw [iteratedDeriv_fun_sub hg hm, smul_sub]
    push_cast
    rfl
  rw [ht, layers.stop_coefficients,
    sum_symmetric_layers (fun ell => layerTaylor f ell d) (fun ell => layerTaylor_negative stops f ell d)]
  have hz := mean_taylor_scaled mean f d
  linear_combination hz

/-- The only surviving layers at degrees one and two are ±1 and ±2. -/
theorem centre_exact (stops : StopMeasurements) (mean : MeanMeasurement)
    (layers : LayerMeasurements) (f : Flux) :
    (centreError f 1,centreError f 2) =
      (chi f/f.q,(3*chi f^2-1)/(4*(f.q:ℝ)^2)) := by
  have h₁ := centre_layer_sum stops mean layers f 1 (by norm_num)
  have h₂ := centre_layer_sum stops mean layers f 2 (by norm_num)
  have hz : layerTaylor f 1 2 = 0 := by
    apply layers.support
    rintro ⟨n, hn⟩
    norm_num at hn
    omega
  norm_num [Finset.sum_range_succ, hz] at h₁ h₂
  have hb₁ := layers.ballistic f 1
  have hb₂ := layers.ballistic f 2
  norm_num [LegendreValue] at hb₁ hb₂
  have hq : (f.q:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt f.q_pos)
  apply Prod.ext
  · apply Complex.ofReal_injective
    push_cast
    apply (eq_div_iff hq).mpr
    linear_combination (f.q:ℂ)*h₁+hb₁
  · apply Complex.ofReal_injective
    push_cast
    apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq))).mpr
    linear_combination (4*(f.q:ℂ)^2)*h₂+2*hb₂

lemma Lambda_one_le (f : Flux) : 1 ≤ Lambda f := by
  have hq : (1:ℝ) ≤ f.q := by exact_mod_cast f.q_pos
  have := Real.log_nonneg hq
  dsimp [Lambda]
  linarith

/-- Corollary 3.5(i): the least allowed displacement controls a fixed
Taylor degree, using Proposition 8.2's bound and Λ ≥ 1. -/
lemma layer_bound_minimum (layers : LayerMeasurements) (f : Flux) (d m k : ℕ)
    (hkm : k ≤ m) (hmd : m ≤ d) :
    ‖layerTaylor f (m:ℤ) d‖ ≤
      ((4/3:ℝ)^(d+2)*12^d/4^d)*Lambda f^(d-k)/(f.q:ℝ)^k := by
  -- Corollary 3.5(i): at fixed degree, the least allowed displacement
  -- dominates the finite sum. Use (8.4), Λ ≥ 1, and q ≥ 1.
  have hq : (1:ℝ) ≤ f.q := by exact_mod_cast f.q_pos
  have hL := Lambda_one_le f
  have hqpos : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  have hL0 : 0 ≤ Lambda f := le_trans (by norm_num) hL
  have h12 : (12:ℝ)^(d-m) ≤ 12^d :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hLp : Lambda f^(d-m) ≤ Lambda f^(d-k) :=
    pow_le_pow_right₀ hL (by omega)
  have hqp : (f.q:ℝ)^k ≤ (f.q:ℝ)^m := pow_le_pow_right₀ hq hkm
  have hb := layers.bound f (m:ℤ) d (by simpa using hmd)
  simp only [Int.natAbs_natCast, mul_pow] at hb
  calc
    ‖layerTaylor f (m:ℤ) d‖ ≤
        (4/3:ℝ)^(d+2)*(12^(d-m)*Lambda f^(d-m))/(4^d*(f.q:ℝ)^m) := hb
    _ ≤ (4/3:ℝ)^(d+2)*(12^d*Lambda f^(d-k))/(4^d*(f.q:ℝ)^k) := by
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul h12 hLp (pow_nonneg hL0 _) (by positivity)) (by positivity))
        (by positivity) (mul_le_mul_of_nonneg_left hqp (by positivity))
    _ = _ := by simp only [div_eq_mul_inv, _root_.mul_inv_rev] <;> ring

/-- The preprint's finite harmonic sum with its Cauchy bound. -/
lemma centre_bound_minimum (stops : StopMeasurements) (mean : MeanMeasurement)
    (layers : LayerMeasurements) (f : Flux) (d k : ℕ) (hd : 1 ≤ d)
    (hz : ∀ m : ℕ, 1 ≤ m → m < k → layerTaylor f (m:ℤ) d = 0) :
    |centreError f d| ≤ (2*d*(4/3:ℝ)^(d+2)*12^d)*
      (Lambda f^(d-k)/(f.q:ℝ)^k) := by
  -- Corollary 3.5, proof: subtract B₀ and bound the at most d
  -- surviving positive harmonics, with the factor 2 for ±ℓ.
  have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  have hL : 0 ≤ Lambda f := le_trans (by norm_num) (Lambda_one_le f)
  let b : ℝ := ((4/3:ℝ)^(d+2)*12^d/4^d)*Lambda f^(d-k)/(f.q:ℝ)^k
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hterm (m : ℕ) (hm : m ∈ Finset.range d) :
      ‖layerTaylor f (m+1:ℕ) d‖ ≤ b := by
    by_cases hmk : m+1 < k
    · rw [hz (m+1) (by omega) hmk, norm_zero]
      exact hb
    · exact layer_bound_minimum layers f d (m+1) k (by omega)
        (by have := Finset.mem_range.mp hm; omega)
  have hs : ‖∑ m ∈ Finset.range d, layerTaylor f (m+1:ℕ) d‖ ≤ d*b := by
    calc
      _ ≤ ∑ m ∈ Finset.range d, ‖layerTaylor f (m+1:ℕ) d‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range d, b := Finset.sum_le_sum hterm
      _ = _ := by simp
  have he := congrArg norm (centre_layer_sum stops mean layers f d hd)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_pow] at he
  norm_num at he
  rw [he]
  calc
    _ ≤ (2*(4:ℝ)^d)*(d*b) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by dsimp [b]; field_simp [hq.ne'] <;> ring

theorem centre_degree_rate (stops : StopMeasurements) (mean : MeanMeasurement)
    (layers : LayerMeasurements) (d : ℕ) (hd : 1 ≤ d) :
    UniformOrder (fun f => centreError f d) (fun f => Lambda f^(d-1)/(f.q:ℝ)) := by
  -- Corollary 3.5(i): the minimum nonzero harmonic is ℓ = 1.
  refine ⟨2*d*(4/3:ℝ)^(d+2)*12^d, by positivity, 0, ?_⟩
  intro f _
  simpa only [pow_one] using centre_bound_minimum stops mean layers f d 1 hd
    (fun m hm hmlt => by omega)

theorem centre_even_degree_rate (stops : StopMeasurements) (mean : MeanMeasurement)
    (layers : LayerMeasurements) (d : ℕ) (hd : 1 ≤ d) (he : Even d) :
    UniformOrder (fun f => centreError f d) (fun f => Lambda f^(d-2)/(f.q:ℝ)^2) := by
  -- Corollary 3.5(i): parity in (8.4) removes ℓ = 1 at even degree,
  -- so the least possible displacement is ℓ = 2.
  refine ⟨2*d*(4/3:ℝ)^(d+2)*12^d, by positivity, 0, ?_⟩
  intro f _
  apply centre_bound_minimum stops mean layers f d 2 hd
  intro m hm hmlt
  have hm1 : m = 1 := by omega
  subst m
  apply layers.support
  rintro ⟨n, hn⟩
  rcases he with ⟨a, ha⟩
  simp only [Int.natAbs_natCast] at hn
  omega

theorem centre_odd_vanish (stops : StopMeasurements) (mean : MeanMeasurement)
    (layers : LayerMeasurements) (f : Flux) (hq : Odd f.q) (d : ℕ) (hd : Odd d) :
    centreError f d = 0 := by
  have he : (fun x => error f (-x)) = error f := by
    funext x
    simp [error, prop1_odd_even f hq, reference_even]
  have hi := iteratedDeriv_comp_neg d (error f) (0:ℝ)
  rw [he, neg_zero, hd.neg_one_pow] at hi
  have hz : iteratedDeriv d (error f) 0 = 0 := by
    simp only [smul_eq_mul, neg_one_mul] at hi
    linarith
  simp [centreError, taylor, hz]

theorem chi_odd (f : Flux) (h : Odd f.q) : chi f = 0 := by
  obtain ⟨k, hk⟩ := h
  unfold chi
  rw [hk]
  push_cast
  rw [show Real.pi * (2*(k:ℝ) + 1) / 2 =
    (k:ℝ)*Real.pi + Real.pi/2 by ring, Real.cos_add]
  simp [Real.sin_nat_mul_pi, Real.cos_pi_div_two]

theorem chi_mod_zero (f : Flux) (h : f.q % 4 = 0) : chi f = 1 := by
  have hq : f.q = 4*(f.q/4) := by omega
  unfold chi
  rw [hq]
  push_cast
  rw [show Real.pi * (4*(f.q/4:ℕ):ℝ) / 2 =
    (2*(f.q/4):ℕ)*Real.pi by push_cast; ring]
  rw [Real.cos_nat_mul_pi]
  simp [pow_mul]

theorem chi_mod_two (f : Flux) (h : f.q % 4 = 2) : chi f = -1 := by
  have hq : f.q = 4*(f.q/4)+2 := by omega
  unfold chi
  rw [hq]
  push_cast
  rw [show Real.pi * (4*(f.q/4:ℕ)+2:ℝ) / 2 =
    (2*(f.q/4)+1:ℕ)*Real.pi by push_cast; ring]
  rw [Real.cos_nat_mul_pi]
  simp [pow_add, pow_mul]

/-- Corollary 3.5: assemble the stopped Fourier coefficient sum,
regular-coordinate Taylor bounds, and odd-density symmetry. -/
theorem centre_from_layers (stops : StopMeasurements) (mean : MeanMeasurement)
    (layers : LayerMeasurements) : CentreConclusions := by
  refine ⟨prop1_centre, centre_degree_rate stops mean layers,
    centre_even_degree_rate stops mean layers, ?_, ?_, ?_,
    centre_odd_vanish stops mean layers⟩
  · intro f h
    rw [centre_exact stops mean layers f, chi_odd f h]
    simp
  · intro f h
    rw [centre_exact stops mean layers f, chi_mod_zero f h]
    have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt f.q_pos)
    congr 1
    field_simp [hq]
    ring
  · intro f h
    rw [centre_exact stops mean layers f, chi_mod_two f h]
    have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt f.q_pos)
    congr 1
    all_goals field_simp [hq]
    all_goals ring

lemma Lambda_rate_zero (k : ℕ) : UniformlyTendsToZero
    (fun f => Lambda f^k/(f.q:ℝ)) := by
  have hq : Tendsto (fun f : Flux => (f.q:ℝ)) denominatorFilter atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_comap
  have hr : Tendsto (fun x : ℝ => (Real.log x)^k/x) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (k:ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have hlim := (hr.comp hq).const_mul ((2:ℝ)^k)
  apply (uniform_zero_iff _).mpr
  apply squeeze_zero_norm' _ (by simpa using hlim)
  filter_upwards [(Real.tendsto_log_atTop.comp hq).eventually (eventually_ge_atTop 1)] with f hf
  change 1 ≤ Real.log (f.q:ℝ) at hf
  have hqpos : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  have hL : 0 ≤ Lambda f := le_trans (by norm_num) (Lambda_one_le f)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  dsimp [Lambda]
  have hh : (1+Real.log f.q)^k ≤ (2*Real.log f.q)^k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  rw [mul_pow] at hh
  simpa only [mul_div_assoc] using (div_le_div_iff_of_pos_right hqpos).mpr hh

lemma uniform_order_zero {a b : Flux → ℝ} (ho : UniformOrder a b)
    (hb : UniformlyTendsToZero b) : UniformlyTendsToZero a := by
  obtain ⟨C, hC, Q, hQ⟩ := ho
  intro ε hε
  obtain ⟨R, hR⟩ := hb (ε/(C+1)) (by positivity)
  refine ⟨max Q R, fun f hf => ?_⟩
  have h₁ := hQ f (le_trans (le_max_left _ _) hf)
  have h₂ := hR f (le_trans (le_max_right _ _) hf)
  have h₃ : |a f| ≤ C*|b f| := h₁.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)
  have h₄ : (C+1)*|b f| < ε := by
    have := (lt_div_iff₀ (by positivity : 0 < C+1)).mp h₂
    nlinarith
  nlinarith [abs_nonneg (b f)]

lemma reference_centre_value : M 0 = 1 := by
  simp [M, K, delta]

lemma centre_coefficient_zero (centre : CentreConclusions) (n : ℕ) :
    UniformlyTendsToZero (fun f => centreError f n) := by
  by_cases hn : n = 0
  · subst n
    intro ε hε
    refine ⟨0, ?_⟩
    intro f _
    simpa [centreError, taylor, error, centre.centre f, reference_centre_value] using hε
  · exact uniform_order_zero (centre.coefficient_rate n (by omega)) (Lambda_rate_zero (n-1))

/-- Theorem 1.1, Step 1: identify the coefficient difference to which
the fixed-degree convergence result is applied. -/
lemma centre_error_taylor (f : Flux) (n : ℕ) :
    centreError f n = taylor (g f) n-taylor M n := by
  have hg : ContDiffAt ℝ n (g f) 0 :=
    (density_analytic f 0 (by constructor <;> norm_num)).contDiffAt
  have hm : ContDiffAt ℝ n M 0 := reference_analytic_centre.contDiffAt
  change (n.factorial : ℝ)⁻¹ • iteratedDeriv n (fun x => g f x-M x) 0 = _
  rw [iteratedDeriv_fun_sub hg hm, smul_sub]
  rfl

lemma coefficient_difference_zero (centre : CentreConclusions) (n : ℕ) :
    UniformlyTendsToZero (fun f => taylor (g f) n-taylor M n) := by
  simpa only [centre_error_taylor] using centre_coefficient_zero centre n

/-- Theorem 1.1, Step 1: positive-Cauchy Taylor tails and fixed-degree
convergence give uniform convergence on every compact subband. -/
lemma compact_from_centre (centre : CentreConclusions) (b : ℝ)
    (hb : 0 ≤ b) (hb1 : b < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ f : Flux, Q ≤ f.q →
      ∀ x : ℝ, |x| ≤ b → |error f x| < ε :=
  Preprint.compact_from_taylor (coefficient_difference_zero centre) b hb hb1

/-- Theorem 1.1, Step 2: propagate a fixed cutoff to both tips and
then let the cutoff approach 1. -/
lemma weighted_from_centre (centre : CentreConclusions) :
    UniformlyTendsToZero weightedError :=
  Preprint.weighted_from_compact (compact_from_centre centre)

lemma reference_nonnegative (x : ℝ) : 0 ≤ M x := by
  apply mul_nonneg (by positivity : 0 ≤ 2/Real.pi)
  apply intervalIntegral.integral_nonneg_of_forall (by positivity : (0:ℝ) ≤ Real.pi/2)
  intro ψ
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

lemma densityMeasure_toReal_set (h : ℝ → ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (hi : IntegrableOn h s) (hn : ∀ x, 0 ≤ h x) :
    (densityMeasure h s).toReal = ∫ x in s, h x := by
  rw [densityMeasure, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hi.aestronglyMeasurable).symm

/-- Theorem 1.1, Step 2: express the L¹ norm as the integral of the
absolute density error, retaining the uniform denominator threshold. -/
lemma l1_error_zero
    (strong : UniformlyTendsToZeroE (fun f => lpError f 1 closedBand)) :
    UniformlyTendsToZero (fun f => ∫ x in closedBand, |error f x|) := by
  intro ε hε
  obtain ⟨Q, hQ⟩ := strong ε hε
  refine ⟨Q, fun f hf => ?_⟩
  have hi := (density_integrable_band f).sub reference_integrable_band
  change Integrable (error f) (volume.restrict closedBand) at hi
  have he : lpError f 1 closedBand =
      ENNReal.ofReal (∫ x in closedBand, |error f x|) := by
    rw [lpError, ENNReal.ofReal_one,
      eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    simp only [Real.norm_eq_abs]
  have hh := hQ f hf
  change lpError f 1 closedBand < ENNReal.ofReal ε at hh
  rw [he] at hh
  rw [abs_of_nonneg (integral_nonneg (fun x => abs_nonneg (error f x)))]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hh

/-- Corollary 1.2, proof Step 3: integrate the L¹ profile limit and use
the evaluation of the reference integral as 32G/π. No fold/moment limit
is used to obtain the bandwidth limit here. -/
theorem bandwidth_limit_of_L1
    (strong : UniformlyTendsToZeroE (fun f => lpError f 1 closedBand)) :
    UniformlyTendsToZero (fun f => bandwidth f-target) := by
  intro ε hε
  obtain ⟨Q, hQ⟩ := l1_error_zero strong (ε/4) (by positivity)
  refine ⟨Q, fun f hf => ?_⟩
  have hbound : |bandwidth f-target| ≤ 4*(∫ x in closedBand, |error f x|) := by
    rw [bandwidth_density, ← reference_band_integral,
      interval_integral_eq_closedBand, interval_integral_eq_closedBand,
      ← mul_sub, abs_mul, show |(4:ℝ)| = 4 by norm_num,
      ← integral_sub (density_integrable_band f) reference_integrable_band]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [Real.norm_eq_abs, error] using
      norm_integral_le_integral_norm (μ := volume.restrict closedBand)
        (fun x => g f x-M x)
  have hsmall := (le_abs_self _).trans_lt (hQ f hf)
  exact hbound.trans_lt (by linarith)

/-- Theorem 1.1 and Corollary 1.2: compact Taylor convergence, paired
edge propagation, angular dominated convergence, the π L¹ estimate, and
integration of the profile. Corollary 3.5 supplies the fixed-degree input. -/
theorem convergence_from_measurements (stops : StopMeasurements)
    (mean : MeanMeasurement) (layers : LayerMeasurements) :
    CentreConclusions ∧ LimitConclusions ∧
    UniformlyTendsToZero (fun f => bandwidth f-target) := by
  have hc := centre_from_layers stops mean layers
  have hu := weighted_from_centre hc
  have h1 := MainSteps.l1_norm_from_weighted hu
  exact ⟨hc,⟨hu,h1⟩,bandwidth_limit_of_L1 h1⟩

/-- Assemble the printed conclusions of Theorems 1.1 and 1.3,
Corollary 1.2, and Corollary 3.5 from the structural scan theorem. -/
theorem prop4 (stops : StopMeasurements) (mean : MeanMeasurement)
    (layers : LayerMeasurements) (circles : CircleMeasurement) :
    BandwidthTheorem ∧ DensityTheorem := by
  obtain ⟨hc,hlim,hbw⟩ := convergence_from_measurements stops mean layers
  have hp := prop16 circles
  obtain ⟨ho,he⟩ := parity_bandwidth hp
  exact ⟨⟨hbw,ho,he⟩,⟨hc,hlim,hp,parity_integrated hp⟩⟩

end HarperSquare
