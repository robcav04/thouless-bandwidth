import HarperSquare.ProveEdges.TouchRootGerm
import HarperSquare.ProveEdges.SimpleEdgeResidue

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Complex Set Filter
namespace HarperSquare.ProveEdges

/-- The positive imaginary touching residue, Proposition 9.2,
Step 2e. The clockwise arc therefore has positive real contribution. -/
lemma touching_boundary_residue (f : Flux) (x ℓ E : ℝ) (hx : x ∈ band)
    (hℓ : ℓ = -1 ∨ ℓ = 1) (hE : (P f).eval E = 4*ℓ)
    (hd : (P f).derivative.eval E = 0) :
    Tendsto (fun w : ℂ => (w-(E:ℂ))*boundaryEnergyIntegrand f x w)
      (𝓝[{w : ℂ | 0 < w.im}] (E:ℂ))
      (𝓝 (Complex.I/(((1-ℓ*x)*Real.sqrt (|(P f).derivative.derivative.eval E/4|):ℝ):ℂ))) := by
  obtain ⟨D, hD, hval, heq⟩ := touching_root_germ f ℓ E hℓ hE hd
  have hc := touch_curvature_inward_rolle f ℓ E hℓ hE hd
  have hdd : (P f).derivative.derivative.eval E ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hc; exact lt_irrefl 0 hc
  have hsqrt : 0 < Real.sqrt (|(P f).derivative.derivative.eval E/4|) :=
    Real.sqrt_pos.mpr (abs_pos.mpr (div_ne_zero hdd (by norm_num)))
  have hDn : D (E:ℂ) ≠ 0 := by
    rw [hval]
    apply mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_) ?_
    · rcases hℓ with rfl | rfl <;> norm_num
    · exact_mod_cast hsqrt.ne'
  have hlev : energyLevel f E = (ℓ:ℂ) := by rw [energyLevel_real, hE]; push_cast; ring
  have hℓx : (ℓ:ℂ)-(x:ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (by rcases hℓ with rfl | rfl <;> linarith [hx.1,hx.2] : ℓ ≠ x)
  have hprod : ContinuousAt (fun w : ℂ => (energyLevel f w-(x:ℂ))*D w) (E:ℂ) :=
    ((energyLevel_analytic f E).continuousAt.sub continuousAt_const).mul hD.continuousAt
  have hlim := hprod.tendsto.inv₀ (mul_ne_zero (by simpa only [hlev] using hℓx) hDn)
  have hscalar : ((energyLevel f E-(x:ℂ))*D (E:ℂ))⁻¹ =
      Complex.I/(((1-ℓ*x)*Real.sqrt (|(P f).derivative.derivative.eval E/4|):ℝ):ℂ) := by
    rw [hlev, hval]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    have he : ((ℓ:ℂ)-(x:ℂ))*(-Complex.I*(ℓ:ℂ)*
        (Real.sqrt (|(P f).derivative.derivative.eval E/4|):ℂ)) =
        -Complex.I*((1-(ℓ:ℂ)*(x:ℂ))*(Real.sqrt (|(P f).derivative.derivative.eval E/4|):ℂ)) := by
      rcases hℓ with rfl | rfl <;> push_cast <;> ring
    rw [he, mul_inv_rev, inv_neg, Complex.inv_I, neg_neg, div_eq_mul_inv]
    ring
  rw [hscalar] at hlim
  apply (hlim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [heq, self_mem_nhdsWithin] with w hw hup
  have hne : w-(E:ℂ) ≠ 0 := by
    intro hz
    have hh := congrArg Complex.im (sub_eq_zero.mp hz)
    simp only [Complex.ofReal_im] at hh
    exact hup.ne' hh
  rw [boundaryEnergyIntegrand, energyBoundaryRoot_upper f w hup, hw]
  field_simp
  <;> ring

end HarperSquare.ProveEdges
