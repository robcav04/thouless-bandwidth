import HarperSquare.Core
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv

noncomputable section
open scoped Topology ComplexConjugate
open Filter Set MeasureTheory
namespace HarperSquare.StopProofs

def clockCoeff (F : ℝ → ℂ) (n : ℤ) : ℂ :=
  (2*Real.pi:ℂ)⁻¹*∫ x in (0:ℝ)..2*Real.pi, phase (-(n:ℝ)*x)*F x

lemma clock_wave_derivative (n : ℤ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => phase (-(n:ℝ)*x))
      (-((n:ℂ)*Complex.I)*phase (-(n:ℝ)*x)) x := by
  convert ((((hasDerivAt_id x).const_mul (-(n:ℝ))).ofReal_comp).mul_const Complex.I).cexp using 1
  · rfl
  · simp only [id_eq,Complex.ofReal_neg,Complex.ofReal_intCast,phase]
    push_cast
    ring

lemma clock_wave_turn (n : ℤ) : phase (-(n:ℝ)*(2*Real.pi))=1 := by
  unfold phase
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I (-n) using 1 <;> push_cast <;> ring

lemma clock_coeff_derivative (F G : ℝ → ℂ)
    (hcF : Continuous F) (hcG : Continuous G)
    (hd : ∀ x, HasDerivAt F (G x) x)
    (hp : F (2*Real.pi)=F 0) (n : ℤ) :
    clockCoeff G n=((n:ℂ)*Complex.I)*clockCoeff F n := by
  have hcW : Continuous (fun x : ℝ => phase (-(n:ℝ)*x)) := by
    unfold phase
    fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := 2*Real.pi)
    hcW.continuousOn hcF.continuousOn (fun x _ => clock_wave_derivative n x)
    (fun x _ => hd x) ((hcW.const_mul (-((n:ℂ)*Complex.I))).intervalIntegrable _ _)
    (hcG.intervalIntegrable _ _)
  rw [clock_wave_turn,hp] at h
  have h0 : phase (-(n:ℝ)*0)=1 := by simp [phase]
  simp only [h0,one_mul,sub_self] at h
  rw [show (fun x => -((n:ℂ)*Complex.I)*phase (-(n:ℝ)*x)*F x)=
      (fun x => -((n:ℂ)*Complex.I)*(phase (-(n:ℝ)*x)*F x)) by funext x; ring,
    intervalIntegral.integral_const_mul] at h
  simp only [neg_mul,zero_sub,neg_neg] at h
  unfold clockCoeff
  simp only [neg_mul]
  rw [h]
  ring

lemma clock_coeff_norm_bound (F : ℝ → ℂ) (n : ℤ) :
    ‖clockCoeff F n‖≤(2*Real.pi)⁻¹*(∫ x in (0:ℝ)..2*Real.pi, ‖F x‖) := by
  unfold clockCoeff
  rw [norm_mul,norm_inv,show ‖(2*Real.pi:ℂ)‖=2*Real.pi by
    norm_num [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (by positivity))
  have h := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume)
    (f := fun x : ℝ => phase (-(n:ℝ)*x)*F x) (by positivity : (0:ℝ)≤2*Real.pi)
  simpa [norm_mul,phase,Complex.norm_exp] using h

lemma clock_coeff_second_bound (F G H : ℝ → ℂ)
    (hcF : Continuous F) (hcG : Continuous G) (hcH : Continuous H)
    (hdF : ∀ x, HasDerivAt F (G x) x) (hdG : ∀ x, HasDerivAt G (H x) x)
    (hpF : F (2*Real.pi)=F 0) (hpG : G (2*Real.pi)=G 0)
    (n : ℤ) (hn : n≠0) :
    ‖clockCoeff F n‖≤((2*Real.pi)⁻¹*(∫ x in (0:ℝ)..2*Real.pi, ‖H x‖))/(n:ℝ)^2 := by
  have h1 := clock_coeff_derivative F G hcF hcG hdF hpF n
  have h2 := clock_coeff_derivative G H hcG hcH hdG hpG n
  have he : clockCoeff H n= -((n:ℂ)^2)*clockCoeff F n := by
    rw [h2,h1]
    linear_combination ((n:ℂ)^2)*clockCoeff F n*Complex.I_sq
  have h := clock_coeff_norm_bound H n
  rw [he,norm_mul,norm_neg,norm_pow,Complex.norm_intCast] at h
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
  exact (le_div_iff₀ (sq_pos_of_ne_zero hnR)).mpr (by simpa only [sq_abs,mul_comm] using h)

lemma clock_coeff_summable (F : ℝ → ℂ) (ha : ∀ x, AnalyticAt ℝ F x)
    (hp : Function.Periodic F (2*Real.pi)) : Summable (clockCoeff F) := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (ha x).continuousAt)
  have ha1 (x : ℝ) : AnalyticAt ℝ (deriv F) x := (ha x).deriv
  have hc1 : Continuous (deriv F) := continuous_iff_continuousAt.mpr (fun x => (ha1 x).continuousAt)
  have hc2 : Continuous (deriv (deriv F)) := continuous_iff_continuousAt.mpr
    (fun x => (ha1 x).deriv.continuousAt)
  have hp1 : deriv F (2*Real.pi)=deriv F 0 := by
    have hshift : HasDerivAt (fun x : ℝ => F (x+2*Real.pi)) (deriv F (2*Real.pi)) 0 := by
      have hId : HasDerivAt (fun x : ℝ => x+2*Real.pi) (1:ℝ) 0 := by
        simpa only [id_eq] using! (hasDerivAt_id (0:ℝ)).add_const (2*Real.pi)
      have hD : HasDerivAt F (deriv F (2*Real.pi)) ((fun x : ℝ => x+2*Real.pi) 0) := by
        simpa only [zero_add] using! (ha (2*Real.pi)).differentiableAt.hasDerivAt
      simpa only [Function.comp_apply,one_smul] using! hD.scomp 0 hId
    have heq : F=ᶠ[𝓝 (0:ℝ)] (fun x => F (x+2*Real.pi)) :=
      Eventually.of_forall (fun x => (hp x).symm)
    have h := hshift.congr_of_eventuallyEq heq
    simpa only [zero_add,mul_one] using h.unique (ha 0).differentiableAt.hasDerivAt
  let C : ℝ := (2*Real.pi)⁻¹*(∫ x in (0:ℝ)..2*Real.pi, ‖deriv (deriv F) x‖)
  have hbound (n : ℤ) (hn : n≠0) : ‖clockCoeff F n‖≤C/(n:ℝ)^2 :=
    clock_coeff_second_bound F (deriv F) (deriv (deriv F)) hc hc1 hc2
      (fun x => (ha x).differentiableAt.hasDerivAt)
      (fun x => (ha1 x).differentiableAt.hasDerivAt) (by simpa using hp 0) hp1 n hn
  have hsum : Summable (fun n : ℤ => C/(n:ℝ)^2) := by
    simpa only [mul_one_div] using (Real.summable_one_div_int_pow.mpr (by norm_num : 1<2)).mul_left C
  apply Summable.of_norm_bounded_eventually hsum
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
  exact hbound n hn

lemma clock_coeff_inversion (F : ℝ → ℂ) (ha : ∀ x, AnalyticAt ℝ F x)
    (hp : Function.Periodic F (2*Real.pi)) : (∑' n : ℤ, clockCoeff F n)=F 0 := by
  letI : Fact (0<2*Real.pi) := ⟨by positivity⟩
  have hc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (ha x).continuousAt)
  let H : C(AddCircle (2*Real.pi),ℂ) := ⟨hp.lift,continuous_coinduced_dom.mpr hc⟩
  have hw (n : ℤ) (x : ℝ) : (fourier (-n) (x : AddCircle (2*Real.pi)):ℂ)=phase (-(n:ℝ)*x) := by
    rw [fourier_coe_apply]
    unfold phase
    congr 1
    push_cast
    field_simp
    <;> ring
  have he (n : ℤ) : fourierCoeff H n=clockCoeff F n := by
    rw [fourierCoeff_eq_intervalIntegral H n 0]
    simp only [zero_add,hw,H,ContinuousMap.coe_mk,Function.Periodic.lift_coe,
      smul_eq_mul,clockCoeff,one_div,Complex.ofReal_inv,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.real_smul]
  have hsum : Summable (fourierCoeff H) := (clock_coeff_summable F ha hp).congr (fun n => (he n).symm)
  have hinv := (has_pointwise_sum_fourier_series_of_summable hsum (0:AddCircle (2*Real.pi))).tsum_eq
  calc
    (∑' n : ℤ, clockCoeff F n)=∑' n : ℤ, fourierCoeff H n*fourier n (0:AddCircle (2*Real.pi)) := by
      apply tsum_congr
      intro n
      rw [he,fourier_eval_zero,mul_one]
    _=F 0 := hinv

lemma clock_coeff_even (F : ℝ → ℂ) (hp : Function.Periodic F (2*Real.pi))
    (he : ∀ x, F (-x)=F x) (n : ℤ) : clockCoeff F (-n)=clockCoeff F n := by
  have hF (x : ℝ) : F (2*Real.pi-x)=F x := by
    rw [show 2*Real.pi-x= -x+2*Real.pi by ring,hp,he]
  have hW (x : ℝ) : phase (-(n:ℝ)*(2*Real.pi-x))=phase (-((-n:ℤ):ℝ)*x) := by
    rw [show -(n:ℝ)*(2*Real.pi-x)= -(n:ℝ)*(2*Real.pi)+(n:ℝ)*x by ring]
    have hphase (a b : ℝ) : phase (a+b)=phase a*phase b := by
      simp [phase,add_mul,Complex.exp_add]
    rw [hphase,clock_wave_turn,one_mul]
    simp
  unfold clockCoeff
  congr 1
  calc
    _=∫ x in (0:ℝ)..2*Real.pi, phase (-(n:ℝ)*(2*Real.pi-x))*F (2*Real.pi-x) := by
      apply intervalIntegral.integral_congr
      intro x _
      change phase (-((-n:ℤ):ℝ)*x)*F x=phase (-(n:ℝ)*(2*Real.pi-x))*F (2*Real.pi-x)
      rw [hF,hW]
    _=∫ x in (0:ℝ)..2*Real.pi, phase (-(n:ℝ)*x)*F x := by
      simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => phase (-(n:ℝ)*x)*F x) (2*Real.pi) (a := 0) (b := 2*Real.pi)

lemma clock_coeff_conjugate (f : ℝ → ℝ) (n : ℤ) :
    conj (clockCoeff (fun x => (f x:ℂ)) n)=clockCoeff (fun x => (f x:ℂ)) (-n) := by
  have hw (x : ℝ) : conj (phase (-(n:ℝ)*x))=phase (-((-n:ℤ):ℝ)*x) := by
    simp [phase,← Complex.exp_conj]
  unfold clockCoeff
  rw [map_mul,map_inv₀,← intervalIntegral.intervalIntegral_conj]
  simp only [map_mul,Complex.conj_ofReal,hw,map_ofNat]

lemma clock_coeff_real (f : ℝ → ℝ) (hp : Function.Periodic f (2*Real.pi))
    (he : ∀ x, f (-x)=f x) (n : ℤ) : (clockCoeff (fun x => (f x:ℂ)) n).im=0 := by
  have hpc : Function.Periodic (fun x => (f x:ℂ)) (2*Real.pi) := fun x => congrArg Complex.ofReal (hp x)
  have hec : ∀ x, (f (-x):ℂ)=(f x:ℂ) := fun x => congrArg Complex.ofReal (he x)
  have h := (clock_coeff_conjugate f n).trans (clock_coeff_even _ hpc hec n)
  have hi := congrArg Complex.im h
  simp only [Complex.conj_im] at hi
  linarith

lemma clock_even_inversion (F : ℝ → ℂ) (ha : ∀ x, AnalyticAt ℝ F x)
    (hp : Function.Periodic F (2*Real.pi)) (he : ∀ x, F (-x)=F x) :
    Summable (fun n : ℕ => clockCoeff F (n+1:ℕ)) ∧
      F 0=clockCoeff F 0+2*∑' n : ℕ, clockCoeff F (n+1:ℕ) := by
  have hinj : Function.Injective (fun n : ℕ => ((n+1:ℕ):ℤ)) := by
    intro n m h
    change (((n+1:ℕ):ℤ))=(((m+1:ℕ):ℤ)) at h
    have hnat : n+1=m+1 := by exact_mod_cast h
    omega
  have hs := (clock_coeff_summable F ha hp).comp_injective hinj
  refine ⟨hs,?_⟩
  have hnat : HasSum (fun n : ℕ => clockCoeff F n)
      (clockCoeff F 0+∑' n : ℕ, clockCoeff F (n+1:ℕ)) := by
    apply HasSum.zero_add (f := fun n : ℕ => clockCoeff F (n:ℤ))
    exact hs.hasSum
  have hneg : HasSum (fun n : ℕ => clockCoeff F (-((n+1:ℕ):ℤ)))
      (∑' n : ℕ, clockCoeff F (n+1:ℕ)) := by
    apply hs.hasSum.congr_fun
    intro n
    exact clock_coeff_even F hp he _
  have hz := (HasSum.of_nat_of_neg_add_one (f := clockCoeff F) hnat hneg).tsum_eq
  rw [clock_coeff_inversion F ha hp] at hz
  linear_combination hz

end HarperSquare.StopProofs
