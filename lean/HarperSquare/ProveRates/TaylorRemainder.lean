import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

/-! Proposition 8.1, Step 3: uniform analytic jet estimates. Cauchy's
estimate bounds the derivative on a smaller disk; the mean value inequality
then bounds the first and second order remainders. -/
noncomputable section
open Set Metric
namespace HarperSquare.Preprint

lemma analytic_deriv_bound_half (h : ℂ → ℂ) (R M : ℝ) (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ h (ball 0 R))
    (hb : ∀ z ∈ ball 0 R, ‖h z‖ ≤ M) (z : ℂ) (hz : ‖z‖ ≤ R/2) :
    ‖deriv h z‖ ≤ 4*M/R := by
  have hsub : closedBall z (R/4) ⊆ ball (0:ℂ) R := by
    intro w hw
    have hd := mem_closedBall.mp hw
    have hn : ‖w‖ ≤ dist w z+‖z‖ := by
      rw [dist_eq_norm]
      calc
        ‖w‖ = ‖(w-z)+z‖ := by rw [sub_add_cancel]
        _ ≤ ‖w-z‖+‖z‖ := norm_add_le _ _
    simp only [mem_ball, dist_zero_right]
    linarith
  have hd := ha.differentiableOn.diffContOnCl_ball hsub
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < R/4) hd
    (fun w hw => hb w (hsub (sphere_subset_closedBall hw)))
  calc
    _ ≤ M/(R/4) := hh
    _ = _ := by field_simp <;> ring

lemma analytic_increment_bound (h : ℂ → ℂ) (R M : ℝ) (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ h (ball 0 R))
    (hb : ∀ z ∈ ball 0 R, ‖h z‖ ≤ M) (x : ℂ) (hx : ‖x‖ ≤ R/2) :
    ‖h x-h 0‖ ≤ (4*M/R)*‖x‖ := by
  have hsub : closedBall (0:ℂ) (R/2) ⊆ ball (0:ℂ) R := by
    intro z hz
    simp only [mem_closedBall, mem_ball, dist_zero_right] at hz ⊢
    linarith
  have hd (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (R/2)) : DifferentiableAt ℂ h z :=
    (ha z (hsub hz)).differentiableAt
  have hbd (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (R/2)) : ‖deriv h z‖ ≤ 4*M/R :=
    analytic_deriv_bound_half h R M hR ha hb z (by simpa only [mem_closedBall, dist_zero_right] using hz)
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le hd hbd (convex_closedBall (0:ℂ) (R/2))
    (show (0:ℂ) ∈ closedBall (0:ℂ) (R/2) by simp; positivity)
    (show x ∈ closedBall (0:ℂ) (R/2) by simpa only [mem_closedBall, dist_zero_right] using hx)
  simpa only [sub_zero] using hh

lemma analytic_quadratic_zero (h : ℂ → ℂ) (R M : ℝ) (hR : 0 < R)
    (ha : AnalyticOnNhd ℂ h (ball 0 R))
    (hb : ∀ z ∈ ball 0 R, ‖h z‖ ≤ M) (h0 : h 0 = 0) (hd0 : deriv h 0 = 0)
    (x : ℂ) (hx : ‖x‖ ≤ R/4) : ‖h x‖ ≤ (32*M/R^2)*‖x‖^2 := by
  have hM : 0 ≤ M := (norm_nonneg (h 0)).trans (hb 0 (mem_ball_self hR))
  have hda : AnalyticOnNhd ℂ (deriv h) (ball (0:ℂ) (R/2)) := by
    intro z hz
    have hz' : z ∈ ball (0:ℂ) R := by
      simp only [mem_ball, dist_zero_right] at hz ⊢
      linarith
    exact (ha z hz').deriv
  have hdb (z : ℂ) (hz : z ∈ ball (0:ℂ) (R/2)) : ‖deriv h z‖ ≤ 4*M/R :=
    analytic_deriv_bound_half h R M hR ha hb z
      (by exact (show ‖z‖ < R/2 by simpa only [mem_ball, dist_zero_right] using hz).le)
  have hder (z : ℂ) (hz : ‖z‖ ≤ R/4) : ‖deriv h z‖ ≤ (32*M/R^2)*‖z‖ := by
    have hh := analytic_increment_bound (deriv h) (R/2) (4*M/R) (by positivity) hda hdb z
      (by linarith)
    rw [hd0, sub_zero] at hh
    have he : 4*(4*M/R)/(R/2) = 32*M/R^2 := by field_simp <;> ring
    rwa [he] at hh
  have hd (z : ℂ) (hz : z ∈ closedBall (0:ℂ) ‖x‖) : DifferentiableAt ℂ h z := by
    have hn : ‖z‖ ≤ ‖x‖ := by simpa only [mem_closedBall, dist_zero_right] using hz
    exact (ha z (by simp only [mem_ball, dist_zero_right]; linarith)).differentiableAt
  have hbd (z : ℂ) (hz : z ∈ closedBall (0:ℂ) ‖x‖) :
      ‖deriv h z‖ ≤ (32*M/R^2)*‖x‖ := by
    have hn : ‖z‖ ≤ ‖x‖ := by simpa only [mem_closedBall, dist_zero_right] using hz
    exact (hder z (hn.trans hx)).trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le hd hbd (convex_closedBall (0:ℂ) ‖x‖)
    (show (0:ℂ) ∈ closedBall (0:ℂ) ‖x‖ by simp)
    (show x ∈ closedBall (0:ℂ) ‖x‖ by simp)
  rw [h0, sub_zero, sub_zero] at hh
  simpa only [pow_two, mul_assoc] using hh

end HarperSquare.Preprint


