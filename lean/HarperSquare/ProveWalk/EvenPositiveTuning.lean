import HarperSquare.ProveWalk.EvenTraceGrowth
import HarperSquare.ProveWalk.FiniteFixedTuning
import HarperSquare.ProveWalk.LevelCriticalPoints

/-! Proposition 7.3 Step 1, chi*x positive: choose a
unit z near one outside the finite critical list and any prescribed
finite list. Vary u=iA from A=1 to a large value; the real trace crosses
the desired level at A>1, with positive real Cayley multiplier. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma imaginary_layer_multiplier (A : ℝ) (hA : 0 < A) :
    layerMultiplier (Complex.I*(A:ℂ)) = Complex.ofReal ((A-1)/(A+1)) := by
  have hAp : (A:ℂ)+1 ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    norm_num at hr
    linarith
  unfold layerMultiplier
  push_cast
  have hn : Complex.I*(A:ℂ)+Complex.I ≠ 0 := by
    rw [show Complex.I*(A:ℂ)+Complex.I = Complex.I*((A:ℂ)+1) by ring]
    exact mul_ne_zero Complex.I_ne_zero hAp
  field_simp [hAp,hn,Complex.I_ne_zero]
  <;> ring

lemma even_positive_fixed_point (f : Flux) (x : ℝ) (hq : Even f.q)
    (hx : 0 < |x| ∧ |x| < 1) (hχx : 0 < chi f*x) (extra : Finset ℂ) :
    ∃ A : ℝ, 1 < A ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ z ∉ extra ∧
      D f (Complex.I*(A:ℂ)) z = (4*x:ℂ) ∧ Dtheta f (Complex.I*(A:ℂ)) z ≠ 0 := by
  obtain ⟨bad,hbad⟩ := exists_finite_critical_z f x hx.2
  obtain ⟨z,hz,hzRe,hzClose,hzAvoid⟩ := unit_circle_avoid_finite_near_one (bad ∪ extra) 1 (by norm_num)
  have hzbad : z ∉ bad := fun he => hzAvoid (Finset.mem_union_left extra he)
  have hzextra : z ∉ extra := fun he => hzAvoid (Finset.mem_union_right bad he)
  have hzn : z ≠ 0 := by intro he; rw [he,norm_zero] at hz; norm_num at hz
  let F : ℝ → ℝ := fun A => chi f*(D f (Complex.I*(A:ℂ)) z).re
  have hGrowth : Tendsto F atTop atTop := even_imaginary_trace_growth f hq z hz hzRe
  have htargetPos : 0 < chi f*(4*x) := by nlinarith [hχx]
  obtain ⟨B,hB,hFB⟩ := ((eventually_gt_atTop (1:ℝ)).and (hGrowth.eventually_gt_atTop (chi f*(4*x)))).exists
  have hFcont : ContinuousOn F (Icc 1 B) := by
    intro A hA
    have hAp : 0 < A := lt_of_lt_of_le (by norm_num) hA.1
    have hAn : Complex.I*(A:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hAp.ne')
    have hpair : ContinuousAt (fun a : ℝ => (Complex.I*(a:ℂ),z)) A :=
      (continuous_const.mul Complex.continuous_ofReal).continuousAt.prodMk continuousAt_const
    have hDc : ContinuousAt (fun a : ℝ => D f (Complex.I*(a:ℂ)) z) A :=
      ContinuousAt.comp (f := fun a : ℝ => (Complex.I*(a:ℂ),z)) (g := fun p : TimePair => D f p.1 p.2)
        (x := A) (D_joint_analytic f (Complex.I*(A:ℂ),z) ⟨hAn,hzn⟩).continuousAt hpair
    exact ((Complex.continuous_re.continuousAt.comp hDc).const_mul (chi f)).continuousWithinAt
  have hcut := (trace_at_channels f z).1
  have hF1 : F 1 = 0 := by simp only [F,Complex.ofReal_one,mul_one,hcut,Complex.zero_re,mul_zero]
  have htarget : chi f*(4*x) ∈ Ioo (F 1) (F B) := by rw [hF1]; exact ⟨htargetPos,hFB⟩
  obtain ⟨A,hA,hFA⟩ := intermediate_value_Ioo hB.le hFcont htarget
  have hAp : 0 < A := lt_trans (by norm_num) hA.1
  have hAn : Complex.I*(A:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hAp.ne')
  have hχne : chi f ≠ 0 := by
    intro he
    have hh := (even_I_power_chi f hq).2
    rw [he,zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
    norm_num at hh
  have hDre : (D f (Complex.I*(A:ℂ)) z).re = 4*x := mul_left_cancel₀ hχne hFA
  have hfix := even_fixed_locus_point f hq A z hz
  have hDreal := trace_real_of_complex_fixed f (Complex.I*(A:ℂ)) z hAn hzn hfix
  have hlevelC : D f (Complex.I*(A:ℂ)) z = Complex.ofReal (4*x) := by
    apply Complex.ext
    · exact hDre
    · simpa only [Complex.ofReal_im] using hDreal
  have hlevel : D f (Complex.I*(A:ℂ)) z = (4*x:ℂ) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using hlevelC
  have hOff := nonzero_level_off_channels f x hx.1 (Complex.I*(A:ℂ)) z hAn hzn hlevel
  exact ⟨A,hA.1,z,hz,hzextra,hlevel,hbad _ _ hAn hzn hOff hlevel hzbad⟩

end HarperSquare.ProveWalk
