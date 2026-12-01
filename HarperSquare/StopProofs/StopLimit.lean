import HarperSquare.StopProofs.TransferStop
import HarperSquare.StopProofs.LocalAnalytic
import HarperSquare.StopProofs.OneSite

noncomputable section
open scoped Topology
open Filter Polynomial
namespace HarperSquare.StopProofs

lemma copy_limit_of_gradient (f : Flux) (z : ℝ → ℂ) (s : ℂ) (e : ℝ)
    (hs : s=Complex.I ∨ s= -Complex.I) (hd : (P f).derivative.eval e≠0)
    (hgrad : Tendsto (fun k : ℝ => (k:ℂ)*Dtheta f (rapidity k) (z k)) (𝓝[≠] (0:ℝ))
      (𝓝 (4*Complex.I*s*((((P f).derivative.eval e):ℝ):ℂ)))) :
    Tendsto (fun k => (2*f.q:ℝ)/|Real.sin k| * |phaseSlope f k (z k)|)
      (𝓝[≠] (0:ℝ)) (𝓝 (rootWeight f e/2)) := by
  let d : ℝ := (P f).derivative.eval e
  have hs0 : s≠0 := by rcases hs with rfl | rfl <;> simp
  have hdC : (d:ℂ)≠0 := by exact_mod_cast hd
  have hA : 4*Complex.I*s*(d:ℂ)≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hs0) hdC
  have hi := hgrad.inv₀ hA
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hi
  have hab := continuous_abs.continuousAt.tendsto.comp hr
  have hη : Tendsto (fun k => |sineQuotient k|) (𝓝[≠] (0:ℝ)) (𝓝 (1:ℝ)) := by
    simpa only [sineQuotient_zero,abs_one] using
      sineQuotient_analytic.continuousAt.abs.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have hscale : Tendsto (fun k => (2*f.q:ℝ)/|sineQuotient k|)
      (𝓝[≠] (0:ℝ)) (𝓝 (2*f.q:ℝ)) := by
    convert! ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (2*f.q:ℝ))
      (𝓝[≠] (0:ℝ)) (𝓝 (2*f.q:ℝ))).div hη (by norm_num)) using 1 <;> simp
  have hvalue : (2*f.q:ℝ)*|((4*Complex.I*s*(d:ℂ))⁻¹).re|=rootWeight f e/2 := by
    have halg (c : ℝ) (hc : |c|=4) :
        (2*f.q:ℝ)*|(((c*d:ℝ):ℂ)⁻¹).re|=(f.q:ℝ)/|d|/2 := by
      rw [← Complex.ofReal_inv,Complex.ofReal_re,abs_inv,abs_mul,hc]
      field_simp [hd]
      <;> ring
    rcases hs with rfl | rfl
    · rw [show 4*Complex.I*Complex.I*(d:ℂ)=((-4*d:ℝ):ℂ) by
        push_cast
        linear_combination 4*(d:ℂ)*Complex.I_sq]
      exact halg (-4) (by norm_num)
    · rw [show 4*Complex.I*(-Complex.I)*(d:ℂ)=((4*d:ℝ):ℂ) by
        push_cast
        linear_combination -4*(d:ℂ)*Complex.I_sq]
      exact halg 4 (by norm_num)
  have hlim := hscale.mul hab
  rw [hvalue] at hlim
  apply hlim.congr'
  have hηne : ∀ᶠ k in 𝓝[≠] (0:ℝ), sineQuotient k≠0 :=
    (sineQuotient_analytic.continuousAt.eventually_ne (by simp [sineQuotient_zero])).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hηne] with k hk hηk
  have hk0 : k≠0 := by simpa using hk
  have hkC : (k:ℂ)≠0 := by exact_mod_cast hk0
  have hP : 1/Dtheta f (rapidity k) (z k)=
      (k:ℂ)*((k:ℂ)*Dtheta f (rapidity k) (z k))⁻¹ := by
    simp only [one_div,mul_inv]
    rw [← mul_assoc,mul_inv_cancel₀ hkC,one_mul]
  have hp : phaseSlope f k (z k)=k*(((k:ℂ)*Dtheta f (rapidity k) (z k))⁻¹).re := by
    rw [phaseSlope,hP,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [Function.comp_apply]
  rw [hp,abs_mul,← sineQuotient_identity k,abs_mul]
  field_simp [abs_ne_zero.mpr hk0,abs_ne_zero.mpr hηk]
  <;> ring

end HarperSquare.StopProofs
