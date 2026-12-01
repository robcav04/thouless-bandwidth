import HarperSquare.Clock
import HarperSquare.ExampleProofs.Quadrants

/-! The physical real-oval elapsed-time calculation cited in Lemma 6.4(ii),
from Example 3.3: the positive clock is the integral of 1/δ, and one full
momentum turn takes 4K. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HarperSquare.ProveFlow

def realClock (x k : ℝ) : ℝ := ∫ r in (0:ℝ)..k, (delta x r)⁻¹
def realAngle (x s : ℝ) : ℝ := Function.invFun (realClock x) s

theorem realClock_deriv (x : ℝ) (hx : |x| < 1) (k : ℝ) :
    HasDerivAt (realClock x) (delta x k)⁻¹ k := by
  have hc := elliptic_integrand_continuous x hx
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem realClock_strictMono (x : ℝ) (hx : |x| < 1) : StrictMono (realClock x) :=
  strictMono_of_hasDerivAt_pos (realClock_deriv x hx)
    (fun k => inv_pos.mpr (ExampleProofs.delta_positive x hx k))

theorem realClock_angle (x : ℝ) (hx : |x| < 1) (s : ℝ) :
    realClock x (realAngle x s) = s :=
  (ExampleProofs.inverse_elliptic_time x hx).1 s

theorem realAngle_clock (x : ℝ) (hx : |x| < 1) (k : ℝ) :
    realAngle x (realClock x k) = k :=
  Function.leftInverse_invFun (realClock_strictMono x hx).injective k

theorem realAngle_deriv (x : ℝ) (hx : |x| < 1) (s : ℝ) :
    HasDerivAt (realAngle x) (delta x (realAngle x s)) s :=
  (ExampleProofs.inverse_elliptic_time x hx).2 s

theorem realClock_shift (x : ℝ) (hx : |x| < 1) (k : ℝ) (n : ℤ) :
    realClock x (k+n*(2*Real.pi)) = realClock x k+n*(4*K x) := by
  let h : ℝ → ℝ := fun r => (delta x r)⁻¹
  have hc : Continuous h := elliptic_integrand_continuous x hx
  have hp : Function.Periodic h (2*Real.pi) := by
    intro r
    simp [h,delta,Real.sin_add_two_pi]
  have hi := hp.intervalIntegral_add_zsmul_eq n k (fun a b => hc.intervalIntegrable a b)
  rw [hp.intervalIntegral_add_eq k 0] at hi
  simp only [zero_add,zsmul_eq_mul] at hi
  have hper : (∫ r in (0:ℝ)..2*Real.pi, h r) = 4*K x :=
    (ExampleProofs.elliptic_quadrants x hx).2
  rw [hper] at hi
  have ha := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 k)
    (hc.intervalIntegrable (μ := volume) k (k+n*(2*Real.pi)))
  change realClock x k + _ = realClock x (k+n*(2*Real.pi)) at ha
  rw [hi] at ha
  exact ha.symm

theorem realAngle_shift (x : ℝ) (hx : |x| < 1) (s : ℝ) (n : ℤ) :
    realAngle x (s+n*(4*K x)) = realAngle x s+n*(2*Real.pi) := by
  apply (realClock_strictMono x hx).injective
  rw [realClock_angle x hx,realClock_shift x hx,realClock_angle x hx]

def orientation (c : Bool) : ℝ := if c then 1 else -1
def physicalAngle (x k₀ : ℝ) (c : Bool) (s : ℝ) : ℝ :=
  realAngle x (orientation c*s+realClock x k₀)
def physicalW (x k₀ : ℝ) (c : Bool) (s : ℝ) : ℂ :=
  phase (-physicalAngle x k₀ c s)
def physicalZ (x k₀ : ℝ) (c : Bool) (s : ℝ) : ℂ :=
  (x*Real.sin (physicalAngle x k₀ c s):ℝ)+
    Complex.I*(orientation c*delta x (physicalAngle x k₀ c s):ℝ)

theorem physicalAngle_zero (x : ℝ) (hx : |x| < 1) (k₀ : ℝ) (c : Bool) :
    physicalAngle x k₀ c 0 = k₀ := by
  simp [physicalAngle,realAngle_clock x hx]

theorem physicalAngle_deriv (x : ℝ) (hx : |x| < 1) (k₀ : ℝ) (c : Bool) (s : ℝ) :
    HasDerivAt (physicalAngle x k₀ c)
      (orientation c*delta x (physicalAngle x k₀ c s)) s := by
  have hl : HasDerivAt (fun r => orientation c*r+realClock x k₀) (orientation c) s := by
    simpa using ((hasDerivAt_id s).const_mul (orientation c)).add_const (realClock x k₀)
  change HasDerivAt (fun r => realAngle x (orientation c*r+realClock x k₀))
    (orientation c*delta x (realAngle x (orientation c*s+realClock x k₀))) s
  simpa only [Function.comp_def,mul_comm] using
    (realAngle_deriv x hx (orientation c*s+realClock x k₀)).comp
      (h := fun r => orientation c*r+realClock x k₀) s hl

theorem physicalW_norm (x k₀ : ℝ) (c : Bool) (s : ℝ) : ‖physicalW x k₀ c s‖ = 1 := by
  simp [physicalW,phase,Complex.norm_exp]

theorem delta_sq (x : ℝ) (hx : |x| < 1) (k : ℝ) :
    delta x k^2 = 1-x^2*Real.sin k^2 :=
  Real.sq_sqrt (Real.sqrt_pos.mp (ExampleProofs.delta_positive x hx k)).le

theorem physicalZ_norm (x : ℝ) (hx : |x| < 1) (k₀ : ℝ) (c : Bool) (s : ℝ) :
    ‖physicalZ x k₀ c s‖ = 1 := by
  have hn := Complex.sq_norm (physicalZ x k₀ c s)
  have hd := delta_sq x hx (physicalAngle x k₀ c s)
  have hre : (physicalZ x k₀ c s).re = x*Real.sin (physicalAngle x k₀ c s) := by
    simp only [physicalZ,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,sub_zero,add_zero]
  have him : (physicalZ x k₀ c s).im = orientation c*delta x (physicalAngle x k₀ c s) := by
    simp only [physicalZ,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,one_mul,zero_add,add_zero]
  rw [Complex.normSq_apply,hre,him] at hn
  cases c <;> simp only [orientation,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul] at hn <;>
    nlinarith [norm_nonneg (physicalZ x k₀ false s),norm_nonneg (physicalZ x k₀ true s)]

theorem physical_delta_deriv (x : ℝ) (hx : |x| < 1) (k₀ : ℝ) (c : Bool) (s : ℝ) :
    HasDerivAt (fun r => delta x (physicalAngle x k₀ c r))
      (-orientation c*x^2*Real.sin (physicalAngle x k₀ c s)*Real.cos (physicalAngle x k₀ c s)) s := by
  have hk := physicalAngle_deriv x hx k₀ c s
  have hsin := (Real.hasDerivAt_sin (physicalAngle x k₀ c s)).comp s hk
  have hpos := ExampleProofs.delta_positive x hx (physicalAngle x k₀ c s)
  have hh := ((hasDerivAt_const s 1).sub ((hsin.pow 2).const_mul (x^2))).sqrt
    (Real.sqrt_pos.mp hpos).ne'
  convert hh using 1 <;> (try rfl)
  simp only [delta,Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,Function.comp_apply]
  field_simp [show Real.sqrt (1-x^2*Real.sin (physicalAngle x k₀ c s)^2) ≠ 0 from hpos.ne']
  ring

theorem physicalW_deriv (x : ℝ) (hx : |x| < 1) (k₀ : ℝ) (c : Bool) (s : ℝ) :
    HasDerivAt (physicalW x k₀ c)
      (-Complex.I*(orientation c*delta x (physicalAngle x k₀ c s):ℝ)*physicalW x k₀ c s) s := by
  change HasDerivAt (fun r => phase (-physicalAngle x k₀ c r)) _ s
  have hk := (physicalAngle_deriv x hx k₀ c s).neg
  have hh := (RowProofs.phase_hasDerivAt (-physicalAngle x k₀ c s)).scomp s hk
  convert hh using 1 <;> (try rfl)
  simp only [physicalW,Function.comp_def,Complex.real_smul,Complex.ofReal_neg]
  ring

theorem physicalZ_deriv (x : ℝ) (hx : |x| < 1) (k₀ : ℝ) (c : Bool) (s : ℝ) :
    HasDerivAt (physicalZ x k₀ c)
      (-Complex.I*(x:ℂ)*(Real.cos (physicalAngle x k₀ c s):ℝ)*physicalZ x k₀ c s) s := by
  have hsin := (Real.hasDerivAt_sin (physicalAngle x k₀ c s)).comp s
    (physicalAngle_deriv x hx k₀ c s)
  have hdelta := physical_delta_deriv x hx k₀ c s
  have hh := ((hsin.const_mul x).ofReal_comp).add
    (((hdelta.const_mul (orientation c)).ofReal_comp).const_mul Complex.I)
  convert hh using 1 <;> (try rfl)
  cases c <;> simp [physicalZ,orientation,Complex.ofReal_mul,Complex.ofReal_neg,Function.comp_def] <;>
    ring_nf <;> (try simp only [Complex.I_sq]) <;> ring

def oneSiteWZVelocity (x : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (-p.1/2*(p.2-p.2⁻¹),-Complex.I*(x:ℂ)/2*p.2*(p.1+p.1⁻¹))

theorem physical_model_deriv (x : ℝ) (hx : |x| < 1) (k₀ : ℝ) (c : Bool) (s : ℝ) :
    HasDerivAt (fun r => (physicalW x k₀ c r,physicalZ x k₀ c r))
      (oneSiteWZVelocity x (physicalW x k₀ c s,physicalZ x k₀ c s)) s := by
  have hw := physicalW_deriv x hx k₀ c s
  have hz := physicalZ_deriv x hx k₀ c s
  have hzunit := physicalZ_norm x hx k₀ c s
  have hwcos : physicalW x k₀ c s+(physicalW x k₀ c s)⁻¹ =
      (2*Real.cos (physicalAngle x k₀ c s):ℝ) := by
    simpa only [physicalW,Real.cos_neg,Complex.ofReal_mul,Complex.ofReal_ofNat] using
      phase_pair (-physicalAngle x k₀ c s)
  convert hw.prodMk hz using 1 <;> (try rfl)
  apply Prod.ext
  · change -physicalW x k₀ c s/2*(physicalZ x k₀ c s-(physicalZ x k₀ c s)⁻¹) =
      -Complex.I*(orientation c*delta x (physicalAngle x k₀ c s):ℝ)*physicalW x k₀ c s
    rw [Complex.inv_eq_conj hzunit]
    simp only [physicalZ]
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  · change -Complex.I*(x:ℂ)/2*physicalZ x k₀ c s*
      (physicalW x k₀ c s+(physicalW x k₀ c s)⁻¹) =
      -Complex.I*(x:ℂ)*(Real.cos (physicalAngle x k₀ c s):ℝ)*physicalZ x k₀ c s
    rw [hwcos]
    push_cast
    ring

theorem phase_eq_iff_int (a b : ℝ) :
    phase a = phase b ↔ ∃ n : ℤ, a = b+n*(2*Real.pi) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    refine ⟨n,?_⟩
    have hi := congrArg Complex.im hn
    simpa [Complex.mul_im] using hi
  · rintro ⟨n,rfl⟩
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨n,?_⟩
    push_cast
    ring

theorem physicalAngle_int_shift (x : ℝ) (hx : |x| < 1) (k₀ : ℝ) (c : Bool)
    (s : ℝ) (n : ℤ) :
    physicalAngle x k₀ c (s+n*(4*K x)) = physicalAngle x k₀ c s+
      ((if c then n else -n):ℤ)*(2*Real.pi) := by
  cases c <;> simp only [physicalAngle,orientation,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul]
  · rw [show -(s+n*(4*K x))+realClock x k₀ =
      (-s+realClock x k₀)+(-n:ℤ)*(4*K x) by push_cast; ring,
      realAngle_shift x hx]
  · rw [show (s+n*(4*K x))+realClock x k₀ =
      (s+realClock x k₀)+n*(4*K x) by ring,realAngle_shift x hx]

theorem physicalW_int_period (x : ℝ) (hx : |x| < 1) (k₀ : ℝ) (c : Bool)
    (s : ℝ) (n : ℤ) : physicalW x k₀ c (s+n*(4*K x)) = physicalW x k₀ c s := by
  apply (phase_eq_iff_int _ _).mpr
  refine ⟨-(if c then n else -n),?_⟩
  rw [physicalAngle_int_shift x hx]
  push_cast
  ring

theorem physicalZ_int_period (x : ℝ) (hx : |x| < 1) (k₀ : ℝ) (c : Bool)
    (s : ℝ) (n : ℤ) : physicalZ x k₀ c (s+n*(4*K x)) = physicalZ x k₀ c s := by
  simp only [physicalZ,physicalAngle_int_shift x hx,delta,Real.sin_add_int_mul_two_pi]

/-- The positive quartic clock traverses each real oval once in 4K; strict
monotonicity and the circle phase classify every return, as in Lemma 6.4(ii). -/
theorem physicalW_returns (x : ℝ) (hx : |x| < 1) (k₀ : ℝ) (c : Bool) (T : ℝ) :
    physicalW x k₀ c T = physicalW x k₀ c 0 ↔ ∃ n : ℤ, T = n*(4*K x) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (phase_eq_iff_int _ _).mp h
    rw [physicalAngle_zero x hx] at hn
    have hk : physicalAngle x k₀ c T = k₀+(-n:ℤ)*(2*Real.pi) := by
      push_cast
      push_cast at hn
      linarith
    have htime : realClock x (physicalAngle x k₀ c T) = orientation c*T+realClock x k₀ :=
      realClock_angle x hx _
    rw [hk,realClock_shift x hx] at htime
    cases c
    · refine ⟨n,?_⟩
      simp only [orientation,Bool.false_eq_true,↓reduceIte,neg_one_mul] at htime
      push_cast at htime
      linarith
    · refine ⟨-n,?_⟩
      simp only [orientation,↓reduceIte,one_mul] at htime
      exact (by simpa using (show T = (-n:ℤ)*(4*K x) by linarith [htime]))
  · rintro ⟨n,rfl⟩
    simpa only [zero_add] using physicalW_int_period x hx k₀ c 0 n

end HarperSquare.ProveFlow
