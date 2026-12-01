import HarperSquare.ProveEdges.BoundaryRegularity
import HarperSquare.ProveEdges.BoundaryArcs
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Complex Set Filter
namespace HarperSquare.ProveEdges

lemma upperPuncture_nhds_le_closed (E : ℝ) :
    𝓝[upperPuncture (E:ℂ)] (E:ℂ) ≤ 𝓝[{w : ℂ | 0 ≤ w.im}] (E:ℂ) := by
  apply nhdsWithin_mono
  intro w hw
  change 0 ≤ w.im
  simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using hw.1

/-- The simple interior residue in Proposition 9.2, Step 2c. -/
lemma interior_boundary_residue (f : Flux) (x E : ℝ) (hx : x ∈ band)
    (hE : (P f).eval E = 4*x) :
    Tendsto (fun w : ℂ => (w-(E:ℂ))*boundaryEnergyIntegrand f x w)
      (𝓝[upperPuncture (E:ℂ)] (E:ℂ))
      (𝓝 (-Complex.I/((|(P f).derivative.eval E|/4:ℝ)*Real.sqrt (1-x^2)))) := by
  have hs : (P f).eval E/4 = x := by rw [hE]; ring
  have hband : |(P f).eval E/4| < 1 := by rw [hs]; exact abs_lt.mpr hx
  have hd := real_energy_interior_regular f E hband
  have hsignsq := realSign_sq_of_ne_zero ((P f).derivative.eval E) hd
  have hsqrt : 0 < Real.sqrt (1-x^2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
  have hlev : energyLevel f E = (x:ℂ) := by rw [energyLevel_real, hs]
  have hfilter : 𝓝[upperPuncture (E:ℂ)] (E:ℂ) ≤ 𝓝[≠] (E:ℂ) :=
    nhdsWithin_mono _ (fun _ hw => hw.2)
  have hsl := (energyLevel_derivative f E).tendsto_slope.mono_left hfilter
  have hk := (energyBoundaryRoot_regular_continuous f E (ne_of_lt hband)).tendsto.mono_left
    (upperPuncture_nhds_le_closed E)
  have hv : energyBoundaryRoot f E = Complex.I*(realSign ((P f).derivative.eval E):ℂ)*
      (Real.sqrt (1-x^2):ℂ) := by
    simp [energyBoundaryRoot, hs, abs_lt.mpr hx]
  have hdn : ((((P f).derivative.eval E/4:ℝ):ℂ)) ≠ 0 := by
    exact_mod_cast div_ne_zero hd (by norm_num : (4:ℝ) ≠ 0)
  have hkn : energyBoundaryRoot f E ≠ 0 := by
    rw [hv]
    apply mul_ne_zero
    · apply mul_ne_zero Complex.I_ne_zero
      have hsn : realSign ((P f).derivative.eval E) ≠ 0 := by
        intro hz
        rw [hz] at hsignsq
        norm_num at hsignsq
      exact_mod_cast hsn
    · exact_mod_cast hsqrt.ne'
  have hh := (hsl.inv₀ hdn).mul (hk.inv₀ hkn)
  have hval : (((((P f).derivative.eval E/4:ℝ):ℂ))⁻¹)*(energyBoundaryRoot f E)⁻¹ =
      -Complex.I/((|(P f).derivative.eval E|/4:ℝ)*Real.sqrt (1-x^2)) := by
    rw [hv]
    rcases hd.lt_or_gt with hn | hp
    · simp only [realSign, if_neg (not_lt.mpr hn.le), if_pos hn, abs_of_neg hn]
      push_cast
      field_simp
      <;> simp [Complex.I_sq]
      <;> ring
    · simp only [realSign, if_pos hp, abs_of_pos hp]
      push_cast
      field_simp
      <;> simp [Complex.I_sq]
      <;> ring
  rw [hval] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [slope_def_field, hlev]
  simp only [boundaryEnergyIntegrand, inv_div, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end HarperSquare.ProveEdges
