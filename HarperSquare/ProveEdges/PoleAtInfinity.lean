import HarperSquare.ProveEdges.EnergyContour

noncomputable section
open scoped Topology
open Filter MeasureTheory Set Complex
namespace HarperSquare.ProveEdges

/-- The large arc of a single pole retains iπ. This is the q=1
symmetric-truncation calculation in Proposition 2.3, Step 1. -/
lemma energy_arc_single_pole_limit (z : ℂ) :
    Tendsto (fun R : ℝ => energyArc (fun w => (w-z)⁻¹) R 0 Real.pi)
      atTop (𝓝 (Real.pi*Complex.I)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  apply squeeze_zero_norm' (a := fun R : ℝ => (2*‖z‖/R)*Real.pi)
  · filter_upwards [eventually_ge_atTop (2*‖z‖+1)] with R hR
    have hRp : 0 < R := by linarith [norm_nonneg z]
    have hRz : ‖z‖ < R := by linarith [norm_nonneg z]
    have he : energyArc (fun w => (w-z)⁻¹) R 0 Real.pi-Real.pi*Complex.I =
        ∫ θ in (0:ℝ)..Real.pi,
          (circleMap 0 R θ*Complex.I)*(circleMap 0 R θ-z)⁻¹-Complex.I := by
      rw [intervalIntegral.integral_sub
        (energyArc_pole_integrable z R 0 Real.pi hRz) intervalIntegrable_const]
      simp [energyArc, intervalIntegral.integral_const, Complex.real_smul]
    rw [he]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq
      (show (2*‖z‖/R)*|Real.pi-0| = (2*‖z‖/R)*Real.pi by
        rw [sub_zero, abs_of_pos Real.pi_pos])
    intro θ _
    let w := circleMap 0 R θ
    have hn : ‖w‖ = R := by simp only [w, norm_circleMap_zero, abs_of_pos hRp]
    have hw : w-z ≠ 0 := by
      intro h
      have he := sub_eq_zero.mp h
      have hh := congrArg norm he
      rw [hn] at hh
      linarith
    have hnorm : R-‖z‖ ≤ ‖w-z‖ := by
      rw [← hn]
      exact norm_sub_norm_le w z
    have halg : (w*Complex.I)*(w-z)⁻¹-Complex.I = Complex.I*z/(w-z) := by
      field_simp [hw]
      <;> ring
    rw [halg, norm_div, norm_mul, Complex.norm_I, one_mul]
    apply (div_le_div_of_nonneg_left (norm_nonneg z) (sub_pos.mpr hRz) hnorm).trans
    apply (div_le_div_iff₀ (sub_pos.mpr hRz) hRp).mpr
    nlinarith [norm_nonneg z]
  · simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul_const Real.pi

lemma symmetric_single_pole_limit (z : ℂ) (hz : 0 < z.im) :
    Tendsto (fun R : ℝ => ∫ E in (-R)..R, ((E:ℂ)-z)⁻¹) atTop
      (𝓝 (Real.pi*Complex.I)) := by
  have ht := (energy_arc_single_pole_limit z).const_sub (2*Real.pi*Complex.I)
  have hc : 2*Real.pi*Complex.I-Real.pi*Complex.I = Real.pi*Complex.I := by ring
  rw [hc] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop ‖z‖] with R hR
  have hh := upper_contour_simple_pole z hz.ne' R hR
  rw [if_pos hz] at hh
  exact (eq_sub_iff_add_eq.mpr hh).symm

end HarperSquare.ProveEdges
