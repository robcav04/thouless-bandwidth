import HarperSquare.ProveEdges.BoundaryArcs

noncomputable section
open scoped Topology
open Filter Set MeasureTheory Complex
namespace HarperSquare.ProveEdges

/-- The small clockwise semicircle contributes -iπ times its boundary
residue. Proposition 9.2, Steps 2c and 2e use the nonzero residues;
Step 2d uses residue zero at the square-root edges. -/
lemma clockwise_strict_boundary_residue_limit (F : ℂ → ℂ) (a A : ℂ)
    (hres : Tendsto (fun w => (w-a)*F w) (𝓝[{w : ℂ | 0 < (w-a).im}] a) (𝓝 A))
    (hint : ∀ᶠ r : ℝ in 𝓝[>] 0, IntervalIntegrable
      (fun θ => (circleMap 0 r θ*Complex.I)*F (a+circleMap 0 r θ)) volume Real.pi 0) :
    Tendsto (clockwiseBoundaryArc F a) (𝓝[>] 0) (𝓝 (-Real.pi*Complex.I*A)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have htol : 0 < ε/(2*Real.pi) := div_pos hε (by positivity)
  have hev := hres.eventually (Metric.ball_mem_nhds A htol)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.mp hev
  filter_upwards [Ioo_mem_nhdsGT hδ, hint] with r hr hi
  have hdiff : clockwiseBoundaryArc F a r-(-Real.pi*Complex.I*A) =
      ∫ θ in Real.pi..0, Complex.I*((circleMap 0 r θ)*F (a+circleMap 0 r θ)-A) := by
    calc
      _ = (∫ θ in Real.pi..0, (circleMap 0 r θ*Complex.I)*F (a+circleMap 0 r θ))-
          ∫ _θ in Real.pi..0, Complex.I*A := by
        simp only [clockwiseBoundaryArc, intervalIntegral.integral_const, sub_zero,
          zero_sub, Complex.real_smul, Complex.ofReal_neg]
        ring
      _ = ∫ θ in Real.pi..0,
          (circleMap 0 r θ*Complex.I)*F (a+circleMap 0 r θ)-Complex.I*A :=
        (intervalIntegral.integral_sub hi intervalIntegrable_const).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro θ _
        dsimp only
        ring
  rw [dist_eq_norm, hdiff]
  have hnorm : ‖∫ θ in Real.pi..0,
      Complex.I*((circleMap 0 r θ)*F (a+circleMap 0 r θ)-A)‖ ≤ ε/(2*Real.pi)*Real.pi := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_).trans_eq
      (show ε/(2*Real.pi)*|0-Real.pi| = ε/(2*Real.pi)*Real.pi by
        rw [zero_sub, abs_neg, abs_of_pos Real.pi_pos])
    have hzero : ∀ᵐ θ : ℝ, θ ∉ ({Real.pi}:Set ℝ) :=
      compl_mem_ae_iff.mpr (measure_singleton Real.pi)
    filter_upwards [hzero] with θ hθne hθ
    have hθ' : θ ∈ Ioo 0 Real.pi := by
      rw [uIoc_of_ge Real.pi_pos.le] at hθ
      exact ⟨hθ.1, lt_of_le_of_ne hθ.2 (by simpa using hθne)⟩
    have hn : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr.1]
    have hu : a+circleMap 0 r θ ∈ {w : ℂ | 0 < (w-a).im} := by
      change 0 < ((a+circleMap 0 r θ)-a).im
      simp only [add_sub_cancel_left, circleMap_zero_im]
      exact mul_pos hr.1 (Real.sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2)
    have hd : a+circleMap 0 r θ ∈ Metric.ball a δ := by
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hn] using hr.2
    have hh := hb ⟨hd, hu⟩
    change dist (((a+circleMap 0 r θ)-a)*F (a+circleMap 0 r θ)) A < ε/(2*Real.pi) at hh
    rw [dist_eq_norm, add_sub_cancel_left] at hh
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hh.le
  apply hnorm.trans_lt
  have he : ε/(2*Real.pi)*Real.pi = ε/2 := by field_simp
  rw [he]
  linarith

end HarperSquare.ProveEdges

