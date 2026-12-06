import HarperSquare.Supplement

/-! Lemma 2.2, Step 3: Rolle exhausts the simple zeros of P'; the
logarithmic second derivative is a strictly negative sum of reciprocal
squares. The inverse weights therefore have strictly positive curvature. -/
noncomputable section
open scoped Topology ENNReal
open Matrix Polynomial Filter Set MeasureTheory
namespace HarperSquare.ProveSite

theorem path_log_second_strict (f : Flux) (hq : 1 < f.q) (E : ℝ)
    (hE : (P f).derivative.eval E ≠ 0) :
    deriv (deriv (pathLogDerivative f)) E < 0 := by
  classical
  obtain ⟨e, he, c, hgap, hr, hcsimple, hpd, hsplit⟩ :=
    rolle_count_of_roots f (prop1_polynomial f).2.1 (path_centre_simple f)
  have hp : (P f).derivative ≠ 0 := derivative_ne_zero.mpr (by
    rw [(prop1_polynomial f).2.1]
    exact f.q_pos.ne')
  have hex := roots_exhausted (P f).derivative hp (f.q-1) hpd c
    (fun i => (hr _).mpr ⟨i,rfl⟩)
  change deriv (deriv (fun y => Real.log |(P f).derivative.eval y|)) E < 0
  rw [log_polynomial_second (P f).derivative hp hsplit hex.2.2 E hE]
  apply neg_neg_of_pos
  apply Finset.sum_pos'
  · intro z _
    exact inv_nonneg.mpr (sq_nonneg _)
  · let i : Fin (f.q-1) := ⟨0,by omega⟩
    have hz : c i ∈ (P f).derivative.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact (hr _).mpr ⟨i,rfl⟩
    have hn : E-c i ≠ 0 := by
      intro hn
      apply hE
      rw [sub_eq_zero.mp hn]
      exact (hr _).mpr ⟨i,rfl⟩
    exact ⟨c i,hz,inv_pos.mpr (sq_pos_of_ne_zero hn)⟩

theorem inverse_weight_second_pos (f : Flux) (hq : 1 < f.q)
    (e : ℝ → ℝ) (x : ℝ) (he : AnalyticAt ℝ e x)
    (hl : (fun y => (P f).eval (e y)) =ᶠ[𝓝 x] (fun y => 4*y)) :
    0 < deriv (deriv (fun y => rootWeight f (e y))) x := by
  rw [prop1_inverse_weight_second f e x he hl]
  have hd := prop1_inverse_branch_regular f e x he.differentiableAt hl
  have hw : 0 < rootWeight f (e x) :=
    div_pos (by exact_mod_cast f.q_pos) (abs_pos.mpr hd)
  have he' : deriv e x ≠ 0 := by
    rw [prop1_inverse_branch_first f e x he.differentiableAt hl]
    exact div_ne_zero (by norm_num) hd
  have hc := path_log_second_strict f hq (e x) hd
  exact mul_pos (mul_pos hw (sq_pos_of_ne_zero he'))
    (by nlinarith [sq_nonneg (deriv (pathLogDerivative f) (e x))])

theorem density_strict_convex (f : Flux) (hq : 1 < f.q) :
    StrictConvexOn ℝ band (g f) := by
  classical
  have ha : ∀ x ∈ band, AnalyticAt ℝ (g f) x :=
    density_analytic_of_roots f (prop1_polynomial f).2.1 (prop1_simple_roots f)
  apply strictConvexOn_of_deriv2_pos' (convex_Ioo (-1:ℝ) 1)
    (fun x hx => (ha x hx).continuousAt.continuousWithinAt)
  intro x hx
  change 0 < deriv (deriv (g f)) x
  obtain ⟨b, hb0, hba, hbl, hg⟩ :=
    density_local_branches f (prop1_polynomial f).2.1 (prop1_simple_roots f) x hx
  have hwa : ∀ i, AnalyticAt ℝ (fun y => rootWeight f (b i y)) x := by
    intro i
    have hd : (P f).derivative.eval (b i x) ≠ 0 := by
      rw [hb0 i]
      exact ((prop1_simple_roots f x hx).2 _ i.property).2
    exact (rootWeight_analytic f (b i x) hd).comp (hba i)
  rw [hg.deriv.deriv_eq, second_deriv_sum _ x hwa]
  have hn : Nonempty ↑(levelRoots f x) := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (levelRoots f x).card by
      rw [(prop1_simple_roots f x hx).1]
      exact f.q_pos)
    exact ⟨⟨e,he⟩⟩
  letI := hn
  exact Finset.sum_pos (fun i _ => inverse_weight_second_pos f hq (b i) x (hba i) (hbl i))
    Finset.univ_nonempty

theorem strict_supporting_tangent (f : Flux) (hq : 1 < f.q) (x : ℝ)
    (hx : x ∈ band) (hne : x ≠ 0) :
    1 + deriv (g f) 0 * x < g f x := by
  have h0 : (0:ℝ) ∈ band := by constructor <;> norm_num
  have hd := (density_analytic_of_roots f (prop1_polynomial f).2.1
    (prop1_simple_roots f) 0 h0).differentiableAt
  rcases hne.lt_or_gt with hn | hp
  · have hh := (density_strict_convex f hq).slope_lt_deriv hx h0 hn hd
    rw [slope_def_field, prop1_centre, zero_sub] at hh
    have hh' := (div_lt_iff₀ (neg_pos.mpr hn)).mp hh
    nlinarith
  · have hh := (density_strict_convex f hq).deriv_lt_slope h0 hx hp hd
    rw [slope_def_field, prop1_centre, sub_zero] at hh
    have hh' := (lt_div_iff₀ hp).mp hh
    nlinarith

/-- Lemma 2.2, Step 3: integrate the supporting tangent at zero. -/
theorem bandwidth_strict (f : Flux) (hq : 1 < f.q) : 8 < bandwidth f := by
  let l : ℝ → ℝ := fun x => 1 + deriv (g f) 0 * x
  have hg : IntervalIntegrable (g f) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact (FoldProofs.density_integrableOn_Icc f (prop1_polynomial f).2.1 (-1) 1).mono_set
      Ioc_subset_Icc_self
  have hl : IntervalIntegrable l volume (-1) 1 :=
    (by fun_prop : Continuous l).intervalIntegrable _ _
  have hband : ∀ᵐ x ∂volume.restrict (Ioc (-1:ℝ) 1), x ∈ band := by
    rw [← Measure.restrict_congr_set (show band =ᵐ[volume] Ioc (-1:ℝ) 1 from Ioo_ae_eq_Ioc)]
    exact ae_restrict_mem measurableSet_Ioo
  have hle : l ≤ᵐ[volume.restrict (Ioc (-1:ℝ) 1)] g f := by
    filter_upwards [hband] with x hx
    by_cases h0 : x = 0
    · simp [l,h0,prop1_centre]
    · exact (strict_supporting_tangent f hq x hx h0).le
  have hsub : Ioo (0:ℝ) 1 ⊆ {x | l x < g f x} := by
    intro x hx
    exact strict_supporting_tangent f hq x ⟨by linarith [hx.1],hx.2⟩ hx.1.ne'
  have hpos : (volume.restrict (Ioc (-1:ℝ) 1)) (Ioo (0:ℝ) 1) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo]
    have hi : Ioo (0:ℝ) 1 ⊆ Ioc (-1:ℝ) 1 := by
      intro x hx
      exact ⟨by linarith [hx.1],hx.2.le⟩
    rw [Set.inter_eq_left.mpr hi]
    norm_num
  have hlt : (volume.restrict (Ioc (-1:ℝ) 1)) {x | l x < g f x} ≠ 0 := by
    intro hz
    exact hpos (measure_mono_null hsub hz)
  have hh := intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
    (by norm_num : (-1:ℝ) ≤ 1) hl hg hle hlt
  have hint : (∫ x in (-1:ℝ)..1, l x) = 2 := by
    dsimp [l]
    have h1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume (-1) 1 := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun x : ℝ => deriv (g f) 0*x) volume (-1) 1 :=
      (by fun_prop : Continuous (fun x : ℝ => deriv (g f) 0*x)).intervalIntegrable _ _
    have hadd : (∫ x in (-1:ℝ)..1, 1+deriv (g f) 0*x) =
        (∫ _x in (-1:ℝ)..1, (1:ℝ)) + (∫ x in (-1:ℝ)..1, deriv (g f) 0*x) :=
      intervalIntegral.integral_add h1 h2
    rw [hadd]
    rw [intervalIntegral.integral_const_mul (deriv (g f) 0) (fun x : ℝ => x), integral_id]
    norm_num
  rw [hint] at hh
  rw [bandwidth_density]
  linarith

theorem one_site_density_bandwidth (f : Flux) (hq : f.q = 1) :
    (∀ x : ℝ, g f x = 1) ∧ bandwidth f = 8 := by
  have hp : P f = X := by
    cases f with
    | mk p q hpos hred hlt =>
      dsimp at hq
      subst q
      apply Polynomial.funext
      intro E
      simp [P, Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.det_unique, openPath]
  have hg : ∀ x : ℝ, g f x = 1 := by
    intro x
    simp [g,levelRoots,rootWeight,hp,hq]
    rw [← C_mul, roots_X_sub_C]
    simp
  refine ⟨hg, ?_⟩
  rw [bandwidth_density]
  simp_rw [hg]
  norm_num

end HarperSquare.ProveSite
