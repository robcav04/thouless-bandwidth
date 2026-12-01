import HarperSquare.LayerSteps.LaplaceIntegral

/-! Proposition 8.2, Step 2: identify the coefficients of the evaluated
angular generating integral with the existing Legendre convention. -/
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.LayerSteps

/-- Coefficient uniqueness for the real parameter t with complex values. -/
lemma coefficients_unique (c d : ℕ → ℂ) (F : ℝ → ℂ)
    (hc : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), HasSum (fun n => c n*(t:ℂ)^n) (F t))
    (hd : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), HasSum (fun n => d n*(t:ℂ)^n) (F t)) : c = d := by
  let p : FormalMultilinearSeries ℝ ℝ ℂ := fun n =>
    ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)
  let q : FormalMultilinearSeries ℝ ℝ ℂ := fun n =>
    ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (d n)
  have hp : HasFPowerSeriesAt F p 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    simpa [p, FormalMultilinearSeries.coeff, ContinuousMultilinearMap.mkPiRing_apply,
      Complex.real_smul, mul_comm] using hc
  have hq : HasFPowerSeriesAt F q 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    simpa [q, FormalMultilinearSeries.coeff, ContinuousMultilinearMap.mkPiRing_apply,
      Complex.real_smul, mul_comm] using hd
  have he := hp.eq_formalMultilinearSeries hq
  funext n
  have h := congrArg (fun s : FormalMultilinearSeries ℝ ℝ ℂ => s n (fun _ => 1)) he
  simpa [p,q] using h

/-- Identify the Legendre generating function at the three values of χ
arising at integral periods. Endpoint/centre formulas merely specify the
existing polynomial convention; no angular recurrence is used. -/
theorem legendre_generating_sum (a t : ℝ) (ha : a=0 ∨ a=1 ∨ a= -1)
    (ht : |t| < 1/4) :
    HasSum (fun n => (LegendreValue n a:ℂ)*(t:ℂ)^n)
      (((Real.sqrt (1-2*a*t+t^2))⁻¹:ℝ):ℂ) := by
  rcases ha with rfl | rfl | rfl
  · have hh := FoldProofs.inverse_sqrt_hasSum (-t^2) (by
      rw [abs_neg, abs_of_nonneg (sq_nonneg t)]
      have := (sq_lt_one_iff_abs_lt_one t).mpr (ht.trans (by norm_num))
      linarith)
    have heven : HasSum (fun n => (LegendreValue (2*n) 0:ℂ)*(t:ℂ)^(2*n))
        (((Real.sqrt (1+t^2))⁻¹:ℝ):ℂ) := by
      have hc := Complex.ofRealCLM.hasSum hh
      change HasSum (fun n => ((bin n*(-t^2)^n:ℝ):ℂ)) (((Real.sqrt (1- -t^2))⁻¹:ℝ):ℂ) at hc
      convert hc using 1
      · funext n
        rw [LayerProofs.legendre_zero_even]
        push_cast
        rw [neg_pow, pow_mul]
        ring
      · congr 2
        ring
    have hodd : HasSum (fun n => (LegendreValue (2*n+1) 0:ℂ)*(t:ℂ)^(2*n+1)) 0 := by
      simp only [LayerProofs.legendre_zero_odd, Complex.ofReal_zero, zero_mul]
      exact hasSum_zero
    simpa using HasSum.even_add_odd
      (f := fun n => (LegendreValue n 0:ℂ)*(t:ℂ)^n) heven hodd
  · have hnorm : ‖t‖ < 1 := by
      simpa only [Real.norm_eq_abs] using ht.trans (by norm_num : (1/4:ℝ)<1)
    have hr : HasSum (fun n : ℕ => t^n) (1-t)⁻¹ := hasSum_geometric_of_norm_lt_one hnorm
    have hh := Complex.ofRealCLM.hasSum hr
    change HasSum (fun n => ((t^n:ℝ):ℂ)) (((1-t)⁻¹:ℝ):ℂ) at hh
    have hs : Real.sqrt (1-2*1*t+t^2) = 1-t := by
      rw [show 1-2*1*t+t^2=(1-t)^2 by ring, Real.sqrt_sq (by linarith [(le_abs_self t).trans_lt ht])]
    simpa only [LayerProofs.legendre_one, Complex.ofReal_one, one_mul, hs, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow] using hh
  · have hnorm : ‖-t‖ < 1 := by
      simpa only [norm_neg, Real.norm_eq_abs] using ht.trans (by norm_num : (1/4:ℝ)<1)
    have hr : HasSum (fun n : ℕ => (-t)^n) (1- -t)⁻¹ := hasSum_geometric_of_norm_lt_one hnorm
    have hh := Complex.ofRealCLM.hasSum hr
    change HasSum (fun n => (((-t)^n:ℝ):ℂ)) (((1- -t)⁻¹:ℝ):ℂ) at hh
    have hs : Real.sqrt (1-2*(-1)*t+t^2) = 1+t := by
      rw [show 1-2*(-1)*t+t^2=(1+t)^2 by ring, Real.sqrt_sq (by linarith [(abs_le.mp ht.le).1])]
    have hterm (n : ℕ) : (LegendreValue n (-1):ℂ)*(t:ℂ)^n = (((-t)^n:ℝ):ℂ) := by
      rw [LayerProofs.legendre_neg_one]
      push_cast
      rw [← mul_pow]
      congr 1
      ring
    rw [hs]
    simpa only [sub_neg_eq_add] using hh.congr_fun hterm

/-- The angular identity used by the mapped leading coefficient, proved
by exactly the generating display in Proposition 8.2, Step 2. -/
theorem laplace_generating (a : ℝ) (ha : a=0 ∨ a=1 ∨ a= -1) (n : ℕ) :
    angularPower a n = (LegendreValue n a:ℂ) := by
  have habs : |a| ≤ 1 := by rcases ha with rfl | rfl | rfl <;> norm_num
  have he := coefficients_unique (angularPower a) (fun n => (LegendreValue n a:ℂ))
    (fun t => (((Real.sqrt (1-2*a*t+t^2))⁻¹:ℝ):ℂ))
    (by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1/4)] with t ht
      have ht' : |t|<1/4 := by simpa [Real.dist_eq] using ht
      rw [← generatingIntegral_value a t habs ht']
      exact angular_generating_sum a t habs ht')
    (by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1/4)] with t ht
      exact legendre_generating_sum a t ha (by simpa [Real.dist_eq] using ht))
  exact congrFun he n

end HarperSquare.LayerSteps
