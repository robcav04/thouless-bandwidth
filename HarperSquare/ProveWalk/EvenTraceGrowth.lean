import HarperSquare.ProveWalk.LargeImaginaryTrace
import HarperSquare.ProveWalk.TraceGrowth
import HarperSquare.ProveWalk.FixedLocusPoints

/-! Proposition 7.3 Step 1, even q: i^q=chi, and the
rank-one trace limit makes chi*D(iA,z) grow positively for unit z near one. -/
set_option autoImplicit false
noncomputable section
open scoped Topology ComplexConjugate
open Filter
namespace HarperSquare.ProveWalk

lemma even_I_power_chi (f : Flux) (hq : Even f.q) :
    Complex.I^f.q = Complex.ofReal (chi f) ∧ chi f^2 = 1 := by
  obtain ⟨m,hm⟩ := hq
  have hχ : chi f = (-1:ℝ)^m := by
    unfold chi
    rw [hm]
    push_cast
    convert Real.cos_nat_mul_pi m using 1 <;> congr 1 <;> ring
  constructor
  · rw [hm,show m+m = 2*m by omega,pow_mul,Complex.I_sq,hχ]
    push_cast
    rfl
  · rw [hχ]
    calc ((-1:ℝ)^m)^2 = ((-1:ℝ)^2)^m := by rw [← pow_mul,← pow_mul]; congr 1; omega
         _ = 1 := by norm_num

lemma even_imaginary_trace_growth (f : Flux) (hq : Even f.q) (z : ℂ)
    (hz : ‖z‖ = 1) (hRe : 0 < z.re) :
    Tendsto (fun A : ℝ => chi f*(D f (Complex.I*(A:ℂ)) z).re) atTop atTop := by
  have hzn : z ≠ 0 := by intro he; rw [he,norm_zero] at hz; norm_num at hz
  have hzInv : z⁻¹ = conj z := by
    have he := congrArg (Inv.inv : ℂ → ℂ) (inv_conj_of_unit z hz)
    simpa only [inv_inv] using he.symm
  have hzSum : z+z⁻¹ = Complex.ofReal (2*z.re) := by
    rw [hzInv]
    apply Complex.ext <;> simp <;> ring
  obtain ⟨hI,hχ⟩ := even_I_power_chi f hq
  have hχC : (chi f:ℂ)*(chi f:ℂ) = 1 := by
    have he : chi f*chi f = 1 := by simpa only [pow_two] using hχ
    exact_mod_cast he
  have hcoef : (chi f:ℂ)*(Complex.I^f.q*(z+z⁻¹)^f.q) = Complex.ofReal ((2*z.re)^f.q) := by
    rw [hI,hzSum,← mul_assoc,hχC,one_mul,Complex.ofReal_pow]
  have hL := (large_imaginary_trace_limit f z hzn).const_mul (chi f:ℂ)
  rw [hcoef] at hL
  have hNormal : Tendsto (fun A : ℝ => ((A:ℂ)^f.q)⁻¹*((chi f:ℂ)*D f (Complex.I*(A:ℂ)) z)) atTop
      (𝓝 (Complex.ofReal ((2*z.re)^f.q))) := by
    convert hL using 1
    funext A
    ring
  have hReal := complex_scaled_real_positive_atTop _ f.q f.q_pos _
    (by exact pow_pos (by linarith : (0:ℝ)<2*z.re) _) hNormal
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hReal

end HarperSquare.ProveWalk
