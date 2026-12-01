import HarperSquare.Clock
import Mathlib.Analysis.Complex.Poisson

/-! Proposition 7.3 Step 3: the uniformly convergent
Fourier series of the disk Poisson kernel is the real part of the
geometric series. These pointwise identities precede integration on Gamma. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveWalk

lemma disk_phase_norm (k : ℝ) : ‖phase k‖ = 1 := by simp [phase,Complex.norm_exp]

lemma phase_nat_multiple (k : ℝ) (n : ℕ) : phase ((n:ℝ)*k) = phase k^n := by
  simp only [phase,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

lemma disk_herglotz_geometric (w : ℂ) (hw : ‖w‖ < 1) (k : ℝ) :
    herglotzRieszKernel 0 w (phase (-k)) = 1+2*((w*phase k)*(1-w*phase k)⁻¹) := by
  let z := phase (-k)
  let r := w*phase k
  have hz : z ≠ 0 := by dsimp [z,phase]; exact Complex.exp_ne_zero _
  have hphase : z*phase k = 1 := by
    dsimp [z]
    rw [← RowProofs.phase_add]
    simp [phase]
  have hr : ‖r‖ < 1 := by simpa only [r,norm_mul,disk_phase_norm,mul_one] using hw
  have hr1 : r ≠ 1 := by intro he; rw [he,norm_one] at hr; exact (lt_irrefl 1) hr
  have hrd : 1-r ≠ 0 := sub_ne_zero.mpr hr1.symm
  have hden : z-w = z*(1-r) := by
    dsimp [r]
    calc z-w = z-w*(z*phase k) := by rw [hphase,mul_one]
         _ = z*(1-w*phase k) := by ring
  have hnum : z+w = z*(1+r) := by
    dsimp [r]
    calc z+w = z+w*(z*phase k) := by rw [hphase,mul_one]
         _ = z*(1+w*phase k) := by ring
  simp only [herglotzRieszKernel,sub_zero]
  change (z+w)/(z-w) = 1+2*(r*(1-r)⁻¹)
  rw [hnum,hden,mul_div_mul_left _ _ hz]
  field_simp [hrd]
  <;> ring

lemma disk_poisson_series (w : ℂ) (hw : ‖w‖ < 1) (k : ℝ) :
    HasSum (fun n : ℕ => 2*(phase (((n+1:ℕ):ℝ)*k)*w^(n+1)).re)
      ((1-‖w‖^2)/‖phase (-k)-w‖^2-1) := by
  let r : ℂ := w*phase k
  have hr : ‖r‖ < 1 := by simpa only [r,norm_mul,disk_phase_norm,mul_one] using hw
  have hs : HasSum (fun n : ℕ => r^(n+1)) (r*(1-r)⁻¹) := by
    simpa only [pow_succ'] using (hasSum_geometric_of_norm_lt_one hr).mul_left r
  have hsum := (Complex.reCLM.hasSum hs).mul_left (2:ℝ)
  have hP : (1-‖w‖^2)/‖phase (-k)-w‖^2 = 1+2*(r*(1-r)⁻¹).re := by
    have hk : poissonKernel 0 w (phase (-k)) = (1-‖w‖^2)/‖phase (-k)-w‖^2 := by
      simp only [poissonKernel,sub_zero,disk_phase_norm,one_pow]
    rw [← hk,poissonKernel_eq_re_herglotzRieszKernel,Function.comp_apply,disk_herglotz_geometric w hw k]
    simp [Complex.mul_re,r]
  rw [hP,add_sub_cancel_left]
  apply hsum.congr_fun
  intro n
  simp only [Complex.reCLM_apply,r,mul_pow,phase_nat_multiple]
  rw [mul_comm (w^(n+1))]

end HarperSquare.ProveWalk
