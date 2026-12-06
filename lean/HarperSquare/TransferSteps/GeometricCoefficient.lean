import HarperSquare.LayerProofs.FourierStop
import HarperSquare.ExampleProofs.LayerAssembly
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! Proposition 4.3, opening paragraph: coefficient extraction in the
uniform geometric resolvent. Differentiation under the compact angular
integral is the formal Taylor-coefficient justification of that expansion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Set Filter
namespace HarperSquare.TransferSteps

theorem averaged_geometric_coefficient (step f : ℝ → ℝ)
    (ha : ∀ a, AnalyticAt ℝ step a) (hb : ∀ a, |step a|≤4)
    (hf : ∀ t : ℝ, |t|<4 → f t=(2*Real.pi)⁻¹*
      ∫ a in (0:ℝ)..2*Real.pi, (1-t/16*step a)⁻¹) (d : ℕ) :
    (16:ℝ)^d*taylor f d = (2*Real.pi)⁻¹*
      ∫ a in (0:ℝ)..2*Real.pi, step a^d := by
  let G : ℝ × ℝ → ℝ := fun p => (1-p.2/16*step p.1)⁻¹
  have hG (p : ℝ × ℝ) (hp : |p.2|<4) : AnalyticAt ℝ G p := by
    have hbound : |p.2/16*step p.1|≤|p.2|/4 := by
      rw [abs_mul,abs_div]
      norm_num
      nlinarith [mul_le_mul_of_nonneg_left (hb p.1) (abs_nonneg p.2)]
    have hden : 1-p.2/16*step p.1≠0 := by linarith [(abs_le.mp hbound).2]
    exact (analyticAt_const.sub ((analyticAt_snd.div_const (c := (16:ℝ))).mul
      ((ha p.1).comp analyticAt_fst))).inv hden
  have he : f=ᶠ[𝓝 0] fun t => (2*Real.pi)⁻¹*∫ a in (0:ℝ)..2*Real.pi, G (a,t) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ)∈Ioo (-4) 4 by constructor <;> norm_num)]
      with t ht
    exact hf t (abs_lt.mpr ht)
  have hder (a : ℝ) : iteratedDeriv d (fun t : ℝ => G (a,t)) 0 =
      (d.factorial:ℝ)*(step a/16)^d := by
    have hh := congrFun (iter_deriv_inv_linear d (-step a/16) (1:ℝ)) 0
    have hfun : (fun t : ℝ => G (a,t)) = fun t => ((-step a/16)*t+1)⁻¹ := by
      funext t; dsimp [G]; congr 1; ring
    rw [hfun,iteratedDeriv_eq_iterate]
    simp only [mul_zero,zero_add,one_zpow,mul_one] at hh
    rw [hh]
    have hs : (-1:ℝ)^d*(-step a/16)^d=(step a/16)^d := by
      rw [← mul_pow]
      congr 1
      ring
    calc
      _ = (d.factorial:ℝ)*((-1:ℝ)^d*(-step a/16)^d) := by ring
      _ = _ := by rw [hs]
  unfold taylor
  rw [he.iteratedDeriv_eq,iteratedDeriv_const_mul_field,
    LayerProofs.iteratedDeriv_parameter_integral hG d 0 (2*Real.pi) (by positivity) 0 (by norm_num)]
  simp_rw [hder,div_pow,div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul]
  have hfac : (d.factorial:ℝ)≠0 := by positivity
  have hpow : (16:ℝ)^d≠0 := by positivity
  rw [show (∫ a in (0:ℝ)..2*Real.pi, step a^d*((16:ℝ)^d)⁻¹) =
    (∫ a in (0:ℝ)..2*Real.pi, step a^d)*((16:ℝ)^d)⁻¹ from
      intervalIntegral.integral_mul_const _ _]
  field_simp [hfac,hpow]
  <;> ring

/-- Proposition 4.3's last paragraph: sum the computed nonzero Fourier
coefficients at the stop and subtract the zero Fourier coefficient.
The support comes from the direct count, not a response-residue formula. -/
theorem centre_layers_with_support (f : Flux)
    (hmean : ∀ x∈band, B f 0 (4*x)=(M x:ℂ)) (d : ℕ)
    (hsupport : ∀ ell : ℤ, d<ell.natAbs → layerTaylor f ell d=0) :
    (centreError f d:ℂ)=2*4^d*∑ ell∈Finset.range d, layerTaylor f (ell+1:ℕ) d := by
  have hg := (density_analytic f 0 (by constructor <;> norm_num)).contDiffAt (n := d)
  have hm := reference_analytic_centre.contDiffAt (n := d)
  have ht : (centreError f d:ℂ)=((taylor (g f) d:ℝ):ℂ)-((taylor M d:ℝ):ℂ) := by
    unfold centreError error taylor
    rw [iteratedDeriv_fun_sub hg hm,smul_sub]
    push_cast
    rfl
  rw [ht,LayerProofs.stop_coefficients f d hsupport,
    sum_symmetric_layers (fun ell => layerTaylor f ell d)
      (fun ell => layerTaylor_negative prop7 f ell d)]
  have hz := ExampleProofs.mean_taylor_at f hmean d
  linear_combination hz

end HarperSquare.TransferSteps
