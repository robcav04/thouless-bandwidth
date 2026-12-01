import HarperSquare.Interfaces
import HarperSquare.ProveSiteRes.DensityMeasure
import HarperSquare.FoldProofs.LogBound
import HarperSquare.FoldProofs.ReferenceContinuity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

theorem log_one_div (a : ℝ) : Real.log (1/a) = -Real.log a := by
  rw [one_div, Real.log_inv]

theorem elliptic_delta_positive (r ψ : ℝ) (hr : |r| < 1) : 0 < delta r ψ := by
  apply Real.sqrt_pos.mpr
  have hs : Real.sin ψ^2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (Real.cos ψ)]
  have hr2 := (sq_lt_one_iff_abs_lt_one r).mpr hr
  change 0 < 1-r^2*Real.sin ψ^2
  nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg r)]

/-- A.1, after (A.1): at complementary modulus, the endpoint integrand
is bounded below by the reciprocal of distance plus the small modulus.
This is the elementary logarithmic endpoint estimate for K. -/
theorem complementary_K_lower (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    Real.log (1/a) ≤ K (Real.sqrt (1-a^2)) := by
  let r := Real.sqrt (1-a^2)
  let L := Real.pi/2
  have ha2 : 0 ≤ 1-a^2 := by nlinarith
  have hr2 : r^2 = 1-a^2 := Real.sq_sqrt ha2
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : |r| < 1 := by rw [abs_of_nonneg hr0]; nlinarith
  have hL : 0 < L := Real.pi_div_two_pos
  have hc : ContinuousOn (fun ψ : ℝ => (a+L-ψ)⁻¹) (Icc 0 L) :=
    (by fun_prop : Continuous (fun ψ : ℝ => a+L-ψ)).continuousOn.inv₀
      (fun ψ hψ => ne_of_gt (by linarith [hψ.2]))
  have hi := (elliptic_integrand_continuous r hr1).intervalIntegrable (μ := volume) 0 L
  have hb := intervalIntegral.integral_mono_on hL.le
    (hc.intervalIntegrable_of_Icc hL.le) hi (fun ψ hψ => show
      (a+L-ψ)⁻¹ ≤ (delta r ψ)⁻¹ from by
        have hu : 0 ≤ L-ψ := by linarith [hψ.2]
        have hcos : |Real.cos ψ| ≤ L-ψ := by
          have hsin := Real.abs_sin_le_abs (x := L-ψ)
          rw [Real.sin_sub, show Real.sin L = 1 from Real.sin_pi_div_two,
            show Real.cos L = 0 from Real.cos_pi_div_two, one_mul, zero_mul,
            sub_zero, abs_of_nonneg hu] at hsin
          exact hsin
        have hrad : 0 ≤ 1-r^2*Real.sin ψ^2 := by
          nlinarith [sq_nonneg (Real.cos ψ), Real.sin_sq_add_cos_sq ψ,
            mul_nonneg (sq_nonneg r) (sq_nonneg (Real.cos ψ))]
        have hδ : delta r ψ ≤ a+L-ψ := by
          have hs := Real.sq_sqrt hrad
          have hcos2 : Real.cos ψ^2 ≤ (L-ψ)^2 := by
            nlinarith [sq_abs (Real.cos ψ), abs_nonneg (Real.cos ψ)]
          have hmul : r^2*Real.cos ψ^2 ≤ (L-ψ)^2 := by
            nlinarith [sq_nonneg (Real.cos ψ), mul_nonneg (sq_nonneg a)
              (sq_nonneg (Real.cos ψ))]
          have htrig := congrArg (fun z : ℝ => r^2*z) (Real.sin_sq_add_cos_sq ψ)
          dsimp [delta]
          nlinarith [Real.sqrt_nonneg (1-r^2*Real.sin ψ^2), mul_nonneg ha.le hu]
        exact inv_anti₀ (elliptic_delta_positive r ψ hr1) hδ)
  have he : (∫ ψ in (0:ℝ)..L, (a+L-ψ)⁻¹) = Real.log (a+L)-Real.log a := by
    rw [intervalIntegral.integral_comp_sub_left, add_sub_cancel_right, sub_zero,
      integral_inv_of_pos ha (by linarith), Real.log_div (by linarith) ha.ne']
  rw [he] at hb
  have hp : 1 ≤ a+L := by dsimp [L]; linarith [Real.pi_gt_three]
  have hl := Real.log_nonneg hp
  rw [log_one_div]
  exact le_trans (by linarith) hb

/-- The exact square relation supplies the logarithmic upper estimate for
the complementary modulus; no boundary-resolvent identity is assumed. -/
theorem complementary_K_upper : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ,
    0 < a → a < Real.exp (-1) → K (Real.sqrt (1-a^2)) ≤ C*Real.log (1/a) := by
  obtain ⟨C,hC,hbound⟩ := FoldProofs.logarithmic_bound
  refine ⟨(Real.pi/2)*C*(3+Real.log 2), by positivity, ?_⟩
  intro a ha hsmall
  have ha1 : a < 1 := hsmall.trans (by simpa using Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0))
  let r := Real.sqrt (1-a^2)
  have hr2 : r^2 = 1-a^2 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by nlinarith
  have hband : r ∈ band := ⟨by linarith, hr1⟩
  have hrel : 1-r = a^2/(1+r) := by
    apply (eq_div_iff (by linarith : 1+r ≠ 0)).mpr
    nlinarith
  have hlog : |Real.log (1-|r|)| ≤ 2*Real.log (1/a)+Real.log 2 := by
    rw [abs_of_nonneg hr0]
    have hnonpos : Real.log (1-r) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    rw [abs_of_nonpos hnonpos, hrel, Real.log_div (by positivity) (by linarith),
      Real.log_pow, log_one_div]
    have h := Real.log_le_log (by linarith : 0 < 1+r) (by linarith : 1+r ≤ 2)
    norm_num only [Nat.cast_ofNat]
    linarith
  have hlog1 : 1 ≤ Real.log (1/a) := by
    have hh := Real.log_lt_log ha hsmall
    rw [Real.log_exp] at hh
    rw [log_one_div]
    linarith
  have hM := le_trans (le_abs_self (M r)) (hbound r hband)
  have hcoef : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hlog hC.le
  have hM' : M r ≤ C*(3+Real.log 2)*Real.log (1/a) := by
    have hh := mul_nonneg (show 0 ≤ Real.log (1/a)-1 by linarith) (show 0 ≤ 1+Real.log 2 by linarith)
    nlinarith
  have he : K r = (Real.pi/2)*M r := by unfold M; field_simp
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hM' (by positivity : 0 ≤ Real.pi/2)
  nlinarith

/-- A.1, after (A.1): the centre singularity is logarithmic on both sides. -/
theorem density_log_bounds : ∃ c C ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε ∧
    ∀ t : ℝ, 0 < |t| → |t| < ε →
      c*Real.log (1/|t|) ≤ squareSiteDensity t ∧
      squareSiteDensity t ≤ C*Real.log (1/|t|) := by
  obtain ⟨C,hC,hbound⟩ := complementary_K_upper
  refine ⟨1/(2*Real.pi^2), C*(1+Real.log 4)/(2*Real.pi^2), Real.exp (-1),
    by positivity, by positivity, Real.exp_pos _, ?_⟩
  intro t ht hsmall
  have ht1 : |t| < 1 := hsmall.trans (by simpa using Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0))
  have ha : 0 < |t|/4 := by positivity
  have ha1 : |t|/4 < 1 := by linarith
  have hasmall : |t|/4 < Real.exp (-1) := by linarith
  have hlog1 : 1 ≤ Real.log (1/|t|) := by
    have hh := Real.log_lt_log ht hsmall
    rw [Real.log_exp] at hh
    rw [log_one_div]
    linarith
  have hlog : Real.log (1/(|t|/4)) = Real.log 4+Real.log (1/|t|) := by
    rw [log_one_div, Real.log_div ht.ne' (by norm_num), log_one_div]
    ring
  have he : (|t|/4)^2 = (t/4)^2 := by rw [div_pow, sq_abs, div_pow]
  have hl := complementary_K_lower (|t|/4) ha ha1
  have hu := hbound (|t|/4) ha hasmall
  rw [he, hlog] at hl hu
  rw [squareSiteDensity, if_pos (by linarith : |t| < 4)]
  constructor
  · have hh : Real.log (1/|t|) ≤ K (Real.sqrt (1-(t/4)^2)) :=
      le_trans (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]) hl
    convert div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2*Real.pi^2) using 1 <;> ring
  · have hh : K (Real.sqrt (1-(t/4)^2)) ≤ C*(1+Real.log 4)*Real.log (1/|t|) := by
      have hm := mul_nonneg (show 0 ≤ Real.log (1/|t|)-1 by linarith)
        (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))
      nlinarith
    convert div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2*Real.pi^2) using 1 <;> ring

theorem density_centre_limit : Tendsto squareSiteDensity (𝓝[≠] (0:ℝ)) atTop := by
  obtain ⟨c,C,ε,hc,_,hε,hbound⟩ := density_log_bounds
  have hl : Tendsto (fun t : ℝ => c*Real.log (1/|t|)) (𝓝[≠] (0:ℝ)) atTop := by
    simpa only [log_one_div, Real.log_abs, Function.comp_def] using
      ((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero).const_mul_atTop hc)
  refine tendsto_atTop_mono' _ ?_ hl
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < ε :=
    ((continuous_abs.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0
  exact (hbound t (abs_pos.mpr ht0) ht).1

/-- A.1, the paragraph after (A.1): the interior endpoint value follows
from continuity of K at zero, where K(0)=π/2. This does not assert the
vertical boundary readout, which requires the separate half-value argument. -/
theorem density_interior_edge (s : ℝ) (hs : |s| = 4) :
    Tendsto squareSiteDensity (𝓝[Ioo (-4:ℝ) 4] s) (𝓝 (1/(4*Real.pi))) := by
  have hK : ContinuousAt K 0 := by
    have he : K = fun x : ℝ => (Real.pi/2)*M x := by
      funext x
      unfold M
      field_simp
    rw [he]
    exact continuousAt_const.mul (FoldProofs.reference_continuousAt 0 (by constructor <;> norm_num))
  have hs2 : (s/4)^2 = 1 := by nlinarith [sq_abs s]
  have harg : Real.sqrt (1-(s/4)^2) = 0 := by rw [hs2]; norm_num
  have hargcont : ContinuousAt (fun t : ℝ => Real.sqrt (1-(t/4)^2)) s := by fun_prop
  have hK' : ContinuousAt K (Real.sqrt (1-(s/4)^2)) := by rw [harg]; exact hK
  have hlim : Tendsto (fun t : ℝ => K (Real.sqrt (1-(t/4)^2))/(2*Real.pi^2))
      (𝓝 s) (𝓝 (K (Real.sqrt (1-(s/4)^2))/(2*Real.pi^2))) :=
    (hK'.tendsto.comp hargcont.tendsto).div_const (2*Real.pi^2)
  have hvalue : K (Real.sqrt (1-(s/4)^2))/(2*Real.pi^2) = 1/(4*Real.pi) := by
    rw [harg]
    simp only [K, delta, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul,
      sub_zero, Real.sqrt_one, inv_one, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    field_simp
    <;> ring
  rw [hvalue] at hlim
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : |t| < 4 := abs_lt.mpr ht
  rw [squareSiteDensity, ite_eq_left ht']

end HarperSquare.ProveSiteRes


