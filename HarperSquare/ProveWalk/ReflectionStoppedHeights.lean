import HarperSquare.ProveWalk.DiskHerglotzHeight
import HarperSquare.ProveWalk.PoissonFromLayers

/-! Proposition 7.3 Step 3: evaluate the Poisson readout
at the two stops. Real layer moments retain the full complex Herglotz
integrals, giving g(x) and g(-x). -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveWalk

lemma reflection_stopped_heights (f : Flux) (x : ℝ) (hx : |x| < 1)
    (w : ℝ → ℂ) (T : ℝ) (hT : 0 ≤ T) (hc : Continuous w) (hd : ∀ v, ‖w v‖ < 1)
    (hlayers : ∀ ℓ : ℤ, B f ℓ (4*x) = (2*Real.pi:ℂ)⁻¹ * ∫ v in (0:ℝ)..T, w v^ℓ.natAbs) :
    (2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, (1+w v)/(1-w v)) = (g f x:ℂ) ∧
      (2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, (1-w v)/(1+w v)) = (g f (-x):ℂ) := by
  have ht : |4*x| < 4 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; nlinarith
  have hxband : x ∈ band := abs_lt.mp hx
  have hpoisson := poisson_from_layers f (4*x) ht w T hT hc hd hlayers
  have hm (n : ℕ) : ((2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, w v^n)).im = 0 := by
    have hr := prop7.real_layers f (n:ℤ) (4*x) ht
    rw [hlayers (n:ℤ)] at hr
    simpa only [Int.natAbs_natCast] using hr
  have hP0 : (2*Real.pi)⁻¹*(∫ v in (0:ℝ)..T, (1-‖w v‖^2)/‖1-w v‖^2) = g f x := by
    have he := hpoisson 0
    rw [prop7.zero f x hxband] at he
    simpa only [neg_zero,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero] using he.symm
  have hphase : phase (-Real.pi) = -1 := by
    simp [phase,Complex.ofReal_neg,neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
  have hPpi : (2*Real.pi)⁻¹*(∫ v in (0:ℝ)..T, (1-‖-w v‖^2)/‖1-(-w v)‖^2) = g f (-x) := by
    have hpoint (v : ℝ) : (1-‖-w v‖^2)/‖1-(-w v)‖^2 =
        (1-‖w v‖^2)/‖phase (-Real.pi)-w v‖^2 := by
      rw [hphase,norm_neg,sub_neg_eq_add,show (-1:ℂ)-w v = -(1+w v) by ring,norm_neg]
    calc
      _ = (2*Real.pi)⁻¹*(∫ v in (0:ℝ)..T, (1-‖w v‖^2)/‖phase (-Real.pi)-w v‖^2) := by
        congr 1
        apply intervalIntegral.integral_congr
        intro v hv
        exact hpoint v
      _ = R f Real.pi (4*x) := (hpoisson Real.pi).symm
      _ = g f (-x) := prop7.pi f x hxband
  have hH := disk_herglotz_average_eq w hc T hT hd hm
  have hHneg := disk_herglotz_average_eq (fun v => -w v) hc.neg T hT
    (fun v => by simpa only [norm_neg] using hd v) (disk_negative_moments_real w T hm)
  constructor
  · rw [hP0] at hH
    exact hH
  · rw [hPpi] at hHneg
    simpa only [sub_neg_eq_add,← sub_eq_add_neg] using hHneg

end HarperSquare.ProveWalk
