import HarperSquare.ProveEdges.PolynomialEdgeFactor
import HarperSquare.ProveEdges.TouchRolle
import HarperSquare.ProveEdges.BandRootRealSign
import Mathlib.Topology.Algebra.Field

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Complex ComplexOrder Set Filter Polynomial
namespace HarperSquare.ProveEdges

/-- The quadratic branch at a touch, selected on the upper vertical
ray and continued throughout the upper half-disc. This is the branch
calculation of Proposition 9.2, Step 2e. -/
lemma touching_root_germ (f : Flux) (ℓ E : ℝ) (hℓ : ℓ = -1 ∨ ℓ = 1)
    (hE : (P f).eval E = 4*ℓ) (hd : (P f).derivative.eval E = 0) :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D (E:ℂ) ∧
      D (E:ℂ) = -Complex.I*(ℓ:ℂ)*(Real.sqrt (|(P f).derivative.derivative.eval E/4|):ℂ) ∧
      ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (E:ℂ),
        bandRoot (energyLevel f w) = (w-(E:ℂ))*D w := by
  have hℓsq : ℓ^2 = 1 := by rcases hℓ with rfl | rfl <;> norm_num
  have hℓc : (ℓ:ℂ)^2 = 1 := by exact_mod_cast hℓsq
  have hcurv := touch_curvature_inward_rolle f ℓ E hℓ hE hd
  let d : ℝ := |(P f).derivative.derivative.eval E/4|
  have hdp : 0 < d := abs_pos.mpr (div_ne_zero
    (by intro hh; rw [hh, mul_zero] at hcurv; exact lt_irrefl 0 hcurv) (by norm_num))
  obtain ⟨h, hfac, hval⟩ := energy_quadratic_factor f E hd
  have hsE : (P f).eval E/4 = ℓ := by rw [hE]; ring
  let H₀ : ℂ → ℂ := fun w => (h.map Complex.ofRealHom).eval w/4
  let Q : ℂ → ℂ := fun w => H₀ w*(energyLevel f w+(ℓ:ℂ))
  have hQ : AnalyticAt ℂ Q (E:ℂ) :=
    (((h.map Complex.ofRealHom).differentiable.div_const 4).analyticAt E).mul
      ((energyLevel_analytic f E).add analyticAt_const)
  have hQval : Q (E:ℂ) = -(d:ℂ) := by
    have hh : (h.map Complex.ofRealHom).eval (E:ℂ) = (((h.eval E:ℝ):ℂ)) :=
      Polynomial.eval_map_apply Complex.ofRealHom E
    dsimp [Q, H₀]
    rw [hh, energyLevel_real, hsE, ← Complex.ofReal_ofNat (n := 4), ← Complex.ofReal_div, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, hval]
    change (((P f).derivative.derivative.eval E/8*(ℓ+ℓ):ℝ):ℂ) = -(d:ℂ)
    have hre : (P f).derivative.derivative.eval E/8*(ℓ+ℓ) = -d := by
      rcases hℓ with rfl | rfl
      · have hp : 0 < (P f).derivative.derivative.eval E := by nlinarith
        dsimp [d]
        rw [abs_of_pos (div_pos hp (by norm_num))]
        ring
      · have hn : (P f).derivative.derivative.eval E < 0 := by simpa using hcurv
        dsimp [d]
        rw [abs_of_neg (div_neg_of_neg_of_pos hn (by norm_num))]
        ring
    exact_mod_cast hre
  have hfacQ (w : ℂ) : (energyLevel f w)^2-1 = (w-(E:ℂ))^2*Q w := by
    have hh := hfac w
    rw [hsE] at hh
    dsimp [Q, H₀]
    linear_combination (energyLevel f w+(ℓ:ℂ))*hh+hℓc
  let D : ℂ → ℂ := fun w => -Complex.I*(ℓ:ℂ)*Complex.sqrt (-Q w)
  have hDa : AnalyticAt ℂ D (E:ℂ) := by
    have hs : AnalyticAt ℂ Complex.sqrt (-Q (E:ℂ)) := by
      apply Complex.differentiableOn_sqrt.analyticAt
      rw [hQval, neg_neg]
      apply Complex.isOpen_slitPlane.mem_nhds
      left
      simpa using hdp
    exact analyticAt_const.mul (hs.comp (f := fun w => -Q w) hQ.neg)
  have hDv : D (E:ℂ) = -Complex.I*(ℓ:ℂ)*(Real.sqrt d:ℂ) := by
    dsimp [D]
    rw [hQval, neg_neg, Complex.sqrt_of_nonneg (by exact_mod_cast hdp.le), Complex.ofReal_re]
  have hDs (w : ℂ) : (D w)^2 = Q w := by
    have hsqrt : Complex.sqrt (-Q w)^2 = -Q w :=
      Complex.cpow_nat_inv_pow (-Q w) (by decide : (2:ℕ) ≠ 0)
    dsimp [D]
    rw [mul_pow, mul_pow, neg_sq, Complex.I_sq, hℓc,
      hsqrt]
    ring
  let H : ℂ → ℂ := fun w => (w-(E:ℂ))*D w
  have hHs (w : ℂ) : (H w)^2 = (energyLevel f w)^2-1 := by
    rw [show H w = (w-(E:ℂ))*D w from rfl, mul_pow, hDs, hfacQ]
  have hDsign : 0 < -ℓ*(D (E:ℂ)).im := by
    rw [hDv]
    simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.neg_im,
      Complex.I_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, mul_zero,
      zero_add, add_zero, neg_zero]
    have hh := Real.sqrt_pos.mpr hdp
    nlinarith [hℓsq]
  have hZsign : 0 < ℓ*(energyLevel f E).re := by
    rw [energyLevel_real, hsE, Complex.ofReal_re]
    nlinarith [hℓsq]
  have hev : ∀ᶠ w : ℂ in 𝓝 (E:ℂ), AnalyticAt ℂ D w ∧
      0 < -ℓ*(D w).im ∧ 0 < ℓ*(energyLevel f w).re := by
    filter_upwards [hDa.eventually_analyticAt,
      ((Complex.continuous_im.continuousAt.comp hDa.continuousAt).const_mul (-ℓ)
        ).eventually_const_lt hDsign,
      ((Complex.continuous_re.continuousAt.comp (energyLevel_analytic f E).continuousAt
        ).const_mul ℓ).eventually_const_lt hZsign] with w ha hds hzs
    exact ⟨ha, hds, hzs⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hev
  let S : Set ℂ := Metric.ball (E:ℂ) δ ∩ {w : ℂ | 0 < w.im}
  have hS : IsPreconnected S :=
    ((convex_ball (E:ℂ) δ).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hKc : ContinuousOn (fun w => bandRoot (energyLevel f w)) S := by
    intro w hw
    exact ((bandRoot_analytic _ (upper_energyLevel_exterior f w hw.2)).comp
      (energyLevel_analytic f w)).continuousAt.continuousWithinAt
  have hHc : ContinuousOn H S := by
    intro w hw
    exact ((analyticAt_id.sub analyticAt_const).mul (hb hw.1).1
      ).continuousAt.continuousWithinAt
  have hHnz : ∀ {w : ℂ}, w ∈ S → H w ≠ 0 := by
    intro w hw
    apply mul_ne_zero
    · intro he
      have hh := congrArg Complex.im (sub_eq_zero.mp he)
      simp only [Complex.ofReal_im] at hh
      exact hw.2.ne' hh
    · intro he
      have hh := (hb hw.1).2.1
      rw [he, Complex.zero_im, mul_zero] at hh
      exact lt_irrefl 0 hh
  have hKsign (w : ℂ) (hw : w ∈ S) : 0 < ℓ*(bandRoot (energyLevel f w)).re := by
    have hz := (hb hw.1).2.2
    have hzn : (energyLevel f w).re ≠ 0 := by intro he; rw [he, mul_zero] at hz; exact lt_irrefl 0 hz
    have hh := bandRoot_re_product_pos _ (upper_energyLevel_exterior f w hw.2) hzn
    rcases hℓ with rfl | rfl <;> nlinarith
  let v : ℂ := (E:ℂ)+((δ/2:ℝ):ℂ)*Complex.I
  have hvS : v ∈ S := by
    constructor
    · rw [Metric.mem_ball, dist_eq_norm]
      dsimp [v]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < δ/2), Complex.norm_I, mul_one]
      linarith
    · dsimp [v]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero,
        add_zero, zero_add]
      positivity
  have hHv : 0 < ℓ*(H v).re := by
    have hh := mul_pos (by positivity : 0 < δ/2) (hb hvS.1).2.1
    change 0 < ℓ*(((v-(E:ℂ))*D v).re)
    rw [show v-(E:ℂ) = ((δ/2:ℝ):ℂ)*Complex.I by dsimp [v]; ring]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_sub, mul_one, zero_add]
    nlinarith only [hh]
  have hKv : bandRoot (energyLevel f v) = H v := by
    apply same_square_of_re_product_pos
    · rw [bandRoot_sq _ (exteriorComplex_ne_zero _ (upper_energyLevel_exterior f v hvS.2)), hHs]
    · have hh := mul_pos (hKsign v hvS) hHv
      nlinarith [hℓsq]
  have heq : EqOn (fun w => bandRoot (energyLevel f w)) H S :=
    hS.eq_of_sq_eq hKc hHc (fun w hw => by
      rw [Pi.pow_apply, Pi.pow_apply,
        bandRoot_sq _ (exteriorComplex_ne_zero _ (upper_energyLevel_exterior f w hw.2)), hHs])
      hHnz hvS hKv
  refine ⟨D, hDa, hDv, ?_⟩
  filter_upwards [show ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 < w.im}] (E:ℂ), w ∈ Metric.ball (E:ℂ) δ from
    Filter.mem_of_superset (nhdsWithin_le_nhds (Metric.ball_mem_nhds (E:ℂ) hδ)) (fun _ hw => hw),
    self_mem_nhdsWithin] with w hw hu
  exact heq ⟨hw, hu⟩

end HarperSquare.ProveEdges

