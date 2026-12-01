import HarperSquare.ProveEdges.EnergyBoundary
import HarperSquare.ProveEdges.EnergyDecay

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Filter Set MeasureTheory Complex Bornology Polynomial
namespace HarperSquare.ProveEdges

lemma bandRoot_norm_lower (z : ℂ) (hz : 2 ≤ ‖z‖) : ‖z‖/2 ≤ ‖bandRoot z‖ := by
  have hne : z ≠ 0 := by intro he; rw [he, norm_zero] at hz; norm_num at hz
  have hs : ‖bandRoot z‖^2 = ‖z^2-1‖ := by rw [← norm_pow, bandRoot_sq z hne]
  have hh := norm_sub_norm_le (z^2) (1:ℂ)
  rw [norm_pow, norm_one, ← hs] at hh
  by_contra hn
  have hn' : ‖bandRoot z‖ < ‖z‖/2 := lt_of_not_ge hn
  nlinarith [norm_nonneg (bandRoot z), norm_nonneg z]

lemma exterior_integrand_norm_bound (z : ℂ) (x : ℝ) (hx : |x| < 1) (hz : 2 ≤ ‖z‖) :
    ‖((z-(x:ℂ))*bandRoot z)⁻¹‖ ≤ 4/‖z‖^2 := by
  have hzn : 0 < ‖z‖ := by linarith
  have hsub : ‖z‖/2 ≤ ‖z-(x:ℂ)‖ := by
    have hh := norm_sub_norm_le z (x:ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at hh
    linarith
  have hroot := bandRoot_norm_lower z hz
  rw [norm_inv, norm_mul]
  have hprod : ‖z‖^2/4 ≤ ‖z-(x:ℂ)‖*‖bandRoot z‖ := by
    have hh := mul_le_mul hsub hroot (by positivity) (norm_nonneg _)
    nlinarith
  have hp : 0 < ‖z-(x:ℂ)‖*‖bandRoot z‖ := (by positivity : 0 < ‖z‖^2/4).trans_le hprod
  rw [inv_eq_one_div, div_le_div_iff₀ hp (sq_pos_of_pos hzn)]
  nlinarith

/-- The large-arc estimate common to the energy contours in 2.3 and
9.2. Decay by the second inverse power already suffices for the limit. -/
lemma upper_arc_vanishes_of_quadratic_bound (F : ℂ → ℂ) (C B : ℝ)
    (hB : 0 < B) (hb : ∀ w : ℂ, B ≤ ‖w‖ → ‖F w‖ ≤ C/‖w‖^2) :
    Tendsto (fun R : ℝ => energyArc F R 0 Real.pi) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun R : ℝ => C/R*Real.pi)
  · filter_upwards [eventually_ge_atTop B] with R hR
    have hRp := hB.trans_le hR
    apply (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq
      (show C/R*|Real.pi-0| = C/R*Real.pi by rw [sub_zero, abs_of_pos Real.pi_pos])
    intro θ _
    have hn : ‖circleMap 0 R θ‖ = R := by rw [norm_circleMap_zero, abs_of_pos hRp]
    rw [norm_mul, norm_mul, hn, Complex.norm_I, mul_one]
    have hh := hb (circleMap 0 R θ) (by rwa [hn])
    rw [hn] at hh
    calc
      _ ≤ R*(C/R^2) := mul_le_mul_of_nonneg_left hh hRp.le
      _ = C/R := by field_simp
  · simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul_const Real.pi

/-- Monicity gives the large-arc decay in 9.2, Step 1, also at q=1.
The squared polynomial has degree at least two. -/
lemma boundary_energy_quadratic_decay (f : Flux) (x : ℝ) (hx : x ∈ band) :
    ∃ C B : ℝ, 0 < B ∧ ∀ w : ℂ, B ≤ ‖w‖ →
      ‖boundaryEnergyIntegrand f x w‖ ≤ C/‖w‖^2 := by
  let p := (P f).map Complex.ofRealHom
  have hd : p.natDegree = f.q := by
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective, (prop1_polynomial f).2.1]
  have hp : p ≠ 0 := (prop1_polynomial f).1.map Complex.ofRealHom |>.ne_zero
  have ht : Tendsto (fun w : ℂ => ‖p.eval w‖) (cobounded ℂ) atTop :=
    p.tendsto_norm_atTop (by rw [degree_eq_natDegree hp, hd]; exact_mod_cast f.q_pos)
      tendsto_norm_cobounded_atTop
  obtain ⟨B₁, _, hB₁⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp
    (ht.eventually (eventually_ge_atTop (8:ℝ)))
  obtain ⟨C, B₂, hC, hB₂, hB₂b⟩ := polynomial_inverse_quadratic_decay (p^2) (by
    rw [natDegree_pow, hd]; have := f.q_pos; omega)
  refine ⟨64*C, max B₁ B₂, hB₂.trans_le (le_max_right _ _), ?_⟩
  intro w hw
  have hn : 8 ≤ ‖p.eval w‖ := hB₁ ((le_max_left _ _).trans hw)
  have hnorm : ‖energyLevel f w‖ = ‖p.eval w‖/4 := by
    simp only [energyLevel, norm_div, Complex.norm_ofNat, p]
  have hroot : energyBoundaryRoot f w = bandRoot (energyLevel f w) := by
    apply ite_eq_right_iff.mpr
    rintro ⟨hi, hs⟩
    exfalso
    have he : (w.re:ℂ) = w := by apply Complex.ext <;> simp [hi]
    have hh : ‖energyLevel f w‖ < 1 := by
      rw [← he, energyLevel_real, Complex.norm_real, Real.norm_eq_abs]
      exact hs
    rw [hnorm] at hh
    linarith
  have hb := exterior_integrand_norm_bound (energyLevel f w) x (abs_lt.mpr hx)
    (by rw [hnorm]; linarith)
  have hdec := hB₂b w ((le_max_right _ _).trans hw)
  rw [eval_pow, norm_inv, norm_pow] at hdec
  calc
    ‖boundaryEnergyIntegrand f x w‖ ≤ 4/‖energyLevel f w‖^2 := by
      simpa only [boundaryEnergyIntegrand, hroot] using hb
    _ = 64*(‖p.eval w‖^2)⁻¹ := by
      rw [hnorm]
      field_simp
      <;> norm_num
    _ ≤ 64*(C/‖w‖^2) := mul_le_mul_of_nonneg_left hdec (by norm_num)
    _ = _ := by ring

lemma boundary_energy_large_arc_vanishes (f : Flux) (x : ℝ) (hx : x ∈ band) :
    Tendsto (fun R : ℝ => energyArc (boundaryEnergyIntegrand f x) R 0 Real.pi)
      atTop (𝓝 0) := by
  obtain ⟨C, B, hB, hb⟩ := boundary_energy_quadratic_decay f x hx
  exact upper_arc_vanishes_of_quadratic_bound _ C B hB hb

end HarperSquare.ProveEdges
