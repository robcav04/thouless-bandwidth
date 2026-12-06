import HarperSquare.LayerProofs.ParameterIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.ChangeOrigin

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped Topology
namespace HarperSquare.LayerProofs

theorem fourier_at_zero_finite (H : ℝ → ℂ) (hc : Continuous H)
    (hp : Function.Periodic H (2*Real.pi)) (s : Finset ℤ)
    (hz : ∀ ℓ ∉ s, (2*Real.pi:ℂ)⁻¹ *
      (∫ k in (0:ℝ)..2*Real.pi, phase (-(ℓ:ℝ)*k)*H k) = 0) :
    H 0 = ∑ ℓ ∈ s, (2*Real.pi:ℂ)⁻¹ *
      (∫ k in (0:ℝ)..2*Real.pi, phase (-(ℓ:ℝ)*k)*H k) := by
  letI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  let h : C(AddCircle (2*Real.pi),ℂ) :=
    ⟨AddCircle.liftIco (2*Real.pi) 0 H,
      AddCircle.liftIco_zero_continuous (by simpa using (hp 0).symm) hc.continuousOn⟩
  have hcoeff (ℓ : ℤ) : fourierCoeff h ℓ = (2*Real.pi:ℂ)⁻¹ *
      (∫ k in (0:ℝ)..2*Real.pi, phase (-(ℓ:ℝ)*k)*H k) := by
    rw [fourierCoeff_eq_intervalIntegral h ℓ 0, zero_add]
    simp only [Complex.real_smul, one_div, Complex.ofReal_inv,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
    intro k hk
    dsimp only
    rw [show h (k:AddCircle (2*Real.pi)) = H k from
      AddCircle.liftIco_zero_coe_apply ⟨hk.1.le,hk.2⟩]
    rw [smul_eq_mul, fourier_coe_apply]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]
  have hs : Summable (fourierCoeff h) := summable_of_ne_finset_zero
    (s := s) (fun ℓ hℓ => by rw [hcoeff]; exact hz ℓ hℓ)
  have hh := (has_pointwise_sum_fourier_series_of_summable hs (0:AddCircle (2*Real.pi))).tsum_eq
  simp only [fourier_eval_zero, smul_eq_mul, mul_one] at hh
  rw [tsum_eq_sum (s := s) (fun ℓ hℓ => by rw [hcoeff]; exact hz ℓ hℓ)] at hh
  have h0 : h 0 = H 0 := AddCircle.liftIco_zero_coe_apply (by constructor <;> positivity)
  rw [h0] at hh
  rw [← hh]
  exact Finset.sum_congr rfl (fun ℓ hℓ => hcoeff ℓ)

theorem response_analytic (f : Flux) (p : ℝ × ℝ) (hp : |p.2| < 4) :
    AnalyticAt ℝ (fun kt : ℝ × ℝ => (R f kt.1 kt.2:ℂ)) p :=
  (Complex.ofRealCLM.analyticAt _).comp (prop7.analytic f p.1 p.2 hp)

theorem layer_derivative_integral (f : Flux) (ℓ : ℤ) (d : ℕ) :
    iteratedDeriv d (B f ℓ) 0 = (2*Real.pi:ℂ)⁻¹ *
      ∫ k in (0:ℝ)..2*Real.pi,
        phase (-(ℓ:ℝ)*k)*iteratedDeriv d (fun t : ℝ => (R f k t:ℂ)) 0 := by
  have hA (p : ℝ × ℝ) (hp : |p.2| < 4) :
      AnalyticAt ℝ (fun kt : ℝ × ℝ => phase (-(ℓ:ℝ)*kt.1)*(R f kt.1 kt.2:ℂ)) p := by
    apply AnalyticAt.mul _ (response_analytic f p hp)
    have hinner : AnalyticAt ℝ (fun kt : ℝ × ℝ => (-(ℓ:ℝ)*kt.1:ℝ)) p :=
      analyticAt_const.mul analyticAt_fst
    have hcomplex := (Complex.ofRealCLM.analyticAt _).comp hinner
    exact ((analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp (hcomplex.mul analyticAt_const))
  unfold B
  rw [iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_parameter_integral hA d 0 (2*Real.pi) (by positivity) 0 (by norm_num)]
  congr 1
  apply intervalIntegral.integral_congr
  intro k hk
  simpa only [] using (iteratedDeriv_const_mul_field (n := d)
    (phase (-(ℓ:ℝ)*k)) (fun t : ℝ => (R f k t:ℂ)))

theorem response_derivative_continuous (f : Flux) (d : ℕ) :
    Continuous (fun k => iteratedDeriv d (fun t : ℝ => (R f k t:ℂ)) 0) := by
  have he : (fun k => iteratedDeriv d (fun t : ℝ => (R f k t:ℂ)) 0) =
      (fun k => levelJet (fun kt : ℝ × ℝ => (R f kt.1 kt.2:ℂ)) d (k,0)) := by
    funext k
    exact (levelJet_eq_iteratedDeriv (response_analytic f) d k 0 (by norm_num)).symm
  rw [he]
  exact levelJet_continuous_k (response_analytic f) d 0 (by norm_num)

theorem response_derivative_periodic (f : Flux) (d : ℕ) :
    Function.Periodic (fun k => iteratedDeriv d (fun t : ℝ => (R f k t:ℂ)) 0) (2*Real.pi) := by
  intro k
  have he : (fun t : ℝ => (R f (k+2*Real.pi) t:ℂ)) =ᶠ[𝓝 0]
      (fun t : ℝ => (R f k t:ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-4) 4 by norm_num)] with t ht
    rw [prop7.periodic f k t (abs_lt.mpr ht)]
  exact he.iteratedDeriv_eq d

theorem stop_derivative_sum (f : Flux) (d : ℕ)
    (hsupport : ∀ ℓ : ℤ, d < ℓ.natAbs → layerTaylor f ℓ d = 0) :
    taylor (fun t : ℝ => (R f 0 t:ℂ)) d =
      ∑ ℓ ∈ Finset.Icc (-(d:ℤ)) (d:ℤ), layerTaylor f ℓ d := by
  have hh := fourier_at_zero_finite
    (fun k => iteratedDeriv d (fun t : ℝ => (R f k t:ℂ)) 0)
    (response_derivative_continuous f d) (response_derivative_periodic f d)
    (Finset.Icc (-(d:ℤ)) (d:ℤ)) (by
      intro ℓ hℓ
      rw [← layer_derivative_integral]
      have hzero := hsupport ℓ (by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hℓ
        omega)
      unfold layerTaylor taylor at hzero
      have hfac : (Nat.factorial d:ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
      exact (smul_eq_zero.mp hzero).resolve_left hfac)
  simp only [taylor, hh, Finset.smul_sum, layerTaylor, layer_derivative_integral]

theorem taylor_dilation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ → F) (c : ℝ) (n : ℕ) :
    taylor (fun t => h (c*t)) n = c^n • taylor h n := by
  have hi : ∀ n x, iteratedDeriv n (fun t => h (c*t)) x = c^n • iteratedDeriv n h (c*x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [iteratedDeriv_succ, show iteratedDeriv n (fun t => h (c*t)) =
        (fun t => c^n • iteratedDeriv n h (c*t)) from funext ih,
        deriv_fun_const_smul_field, deriv_comp_mul_left, iteratedDeriv_succ]
      simp [pow_succ, smul_smul, mul_comm]
  simp only [taylor, hi, mul_zero, smul_smul]
  rw [mul_comm]

theorem taylor_ofReal (h : ℝ → ℝ) (d : ℕ) (hh : ContDiffAt ℝ d h 0) :
    taylor (fun x => (h x:ℂ)) d = ((taylor h d:ℝ):ℂ) := by
  have hi : iteratedDeriv d (fun x => (h x:ℂ)) 0 = ((iteratedDeriv d h 0:ℝ):ℂ) := by
    change (iteratedFDeriv ℝ d (Complex.ofRealCLM ∘ h) 0) (fun _ => 1) = _
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hh le_rfl]
    rfl
  simp only [taylor, hi, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]

theorem stop_coefficients (f : Flux) (d : ℕ)
    (hsupport : ∀ ℓ : ℤ, d < ℓ.natAbs → layerTaylor f ℓ d = 0) :
    ((taylor (g f) d:ℝ):ℂ) = 4^d *
      ∑ ℓ ∈ Finset.Icc (-(d:ℤ)) (d:ℤ), layerTaylor f ℓ d := by
  have he : (fun x => (R f 0 (4*x):ℂ)) =ᶠ[𝓝 0] (fun x => (g f x:ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ band by constructor <;> norm_num)] with x hx
    rw [prop7.zero f x hx]
  have ha : AnalyticAt ℝ (g f) 0 := by
    have hR := prop7.analytic f 0 0 (by norm_num)
    have hmap : AnalyticAt ℝ (fun x : ℝ => ((0:ℝ),4*x)) 0 := by fun_prop
    have h := AnalyticAt.comp (f := fun x : ℝ => ((0:ℝ),4*x))
      (g := fun kt : ℝ × ℝ => R f kt.1 kt.2) (by simpa using hR) hmap
    have heR : (fun x => R f 0 (4*x)) =ᶠ[𝓝 0] g f := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ band by constructor <;> norm_num)] with x hx
      exact prop7.zero f x hx
    exact h.congr heR
  have ht : taylor (fun x => (R f 0 (4*x):ℂ)) d = taylor (fun x => (g f x:ℂ)) d := by
    unfold taylor
    rw [he.iteratedDeriv_eq]
  rw [taylor_dilation (fun t : ℝ => (R f 0 t:ℂ)) 4 d,
    taylor_ofReal _ _ ha.contDiffAt, stop_derivative_sum f d hsupport] at ht
  simpa only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_ofNat] using ht.symm

end HarperSquare.LayerProofs
