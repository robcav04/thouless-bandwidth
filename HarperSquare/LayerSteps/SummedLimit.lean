import HarperSquare.Reduction

/-! Remark 8.3: the fixed-degree limit follows from the summed contour
bound itself and the elementary log-power/denominator limit. -/
noncomputable section
open scoped Topology
open HarperSquare.Preprint
namespace HarperSquare.LayerSteps

theorem summed_coefficient_limit (d : ℕ) (hd : 1 ≤ d) :
    UniformlyTendsToZero (fun f => centreError f d) := by
  have he (f : Flux) : centralRadius f ^ (1-(d:ℤ))/(f.q:ℝ) =
      12^(d-1)*(Lambda f^(d-1)/(f.q:ℝ)) := by
    rw [show 1-(d:ℤ) = -((d-1:ℕ):ℤ) by omega,
      zpow_neg, zpow_natCast]
    simp only [centralRadius, inv_pow, inv_inv, mul_pow]
    ring
  have hb : UniformlyTendsToZero
      (fun f => centralRadius f ^ (1-(d:ℤ))/(f.q:ℝ)) := by
    intro ε hε
    have hc : (0:ℝ)<12^(d-1) := by positivity
    obtain ⟨Q,hQ⟩ := Lambda_rate_zero (d-1) (ε/12^(d-1)) (by positivity)
    refine ⟨Q,fun f hf => ?_⟩
    change |centralRadius f ^ (1-(d:ℤ))/(f.q:ℝ)| < ε
    rw [he, abs_mul, abs_of_pos hc]
    simpa [mul_comm] using (lt_div_iff₀ hc).mp (hQ f hf)
  exact uniform_order_zero (summed_coefficient_rate d hd) hb

end HarperSquare.LayerSteps
