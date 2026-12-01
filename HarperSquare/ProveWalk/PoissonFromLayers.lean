import HarperSquare.ProveWalk.DiskPoissonAverage
import HarperSquare.ProveWalk.ScanFourierSeries

/-! Proposition 7.3 Step 3: the integrated geometric
series and the real even scan have identical Fourier coefficients.
Uniform convergence on the compact disk orbit gives the full scan. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace HarperSquare.ProveWalk

lemma poisson_from_layers (f : Flux) (t : ℝ) (ht : |t| < 4)
    (w : ℝ → ℂ) (T : ℝ) (hT : 0 ≤ T) (hc : Continuous w) (hd : ∀ v, ‖w v‖ < 1)
    (hlayers : ∀ ℓ : ℤ, B f ℓ t = (2*Real.pi:ℂ)⁻¹ * ∫ v in (0:ℝ)..T, w v^ℓ.natAbs) :
    ∀ k : ℝ, R f k t = (2*Real.pi)⁻¹ *
      ∫ v in (0:ℝ)..T, (1-‖w v‖^2)/‖phase (-k)-w v‖^2 := by
  have hRa : ∀ r, AnalyticAt ℝ (fun k : ℝ => R f k t) r := by
    intro r
    exact AnalyticAt.comp (f := fun k : ℝ => (k,t)) (g := fun p : ℝ × ℝ => R f p.1 p.2)
      (x := r) (prop7_density_analytic f r t ht) (analyticAt_id.prod analyticAt_const)
  have hRp : Function.Periodic (fun k : ℝ => R f k t) (2*Real.pi) := fun k => prop7.periodic f k t ht
  have hRe : ∀ k : ℝ, R f (-k) t = R f k t := fun k => prop7.even_k f k t ht
  have hm (n : ℕ) : StopProofs.clockCoeff (fun k : ℝ => (R f k t:ℂ)) ((n+1:ℕ):ℤ) =
      (2*Real.pi:ℂ)⁻¹ * ∫ v in (0:ℝ)..T, w v^(n+1) := by
    simpa only [B,StopProofs.clockCoeff,Int.natAbs_natCast] using hlayers ((n+1:ℕ):ℤ)
  have hB0 : B f 0 t = Complex.ofReal (T/(2*Real.pi)) := by
    rw [hlayers 0]
    simp only [Int.natAbs_zero,pow_zero,intervalIntegral.integral_const,sub_zero,
      Complex.real_smul,mul_one]
    push_cast
    ring
  have hB0re : (StopProofs.clockCoeff (fun k : ℝ => (R f k t:ℂ)) 0).re = T/(2*Real.pi) := by
    change (B f 0 t).re = _
    rw [hB0]
    rfl
  intro k
  have hsR := real_even_fourier_series (fun k => R f k t) hRa hRp hRe k
  have hsR' := hsR.congr_fun (fun n => by rw [hm n])
  have hsP := disk_poisson_average_series w hc T hT hd k
  have he := hsR'.unique hsP
  rw [hB0re] at he
  linarith

end HarperSquare.ProveWalk
