import HarperSquare.ProveEdges.RootEnumeration
import HarperSquare.ProveEdges.PolynomialContour

noncomputable section
open scoped Topology
open Polynomial Filter Set
namespace HarperSquare.ProveEdges

def residueValue (f : Flux) (a : ℂ) : ℂ :=
  (((P f).derivative.map Complex.ofRealHom).eval a)⁻¹

def upperEnergyResponse (f : Flux) (z : ℂ) : ℂ :=
  2*f.q*∑ a ∈ (complexLevel f z).roots.toFinset.filter (fun a => 0 < a.im), residueValue f a

lemma upperEnergyResponse_limit (f : Flux) (hq : 1 < f.q) (z : ℂ) (hz : 0 < z.im) :
    Tendsto (fun R : ℝ => (f.q:ℂ)/(Real.pi*Complex.I)*
      ∫ E in (-R)..R, ((((P f).eval E:ℝ):ℂ)-4*z)⁻¹) atTop
      (𝓝 (upperEnergyResponse f z)) := by
  simpa only [upperEnergyResponse, residueValue, complexLevel, derivative_sub,
    derivative_C, sub_zero, derivative_map] using upper_energy_residue_limit f hq z hz

/-- The finite upper-root residue sum is holomorphic in the upper
half-plane, as used before its boundary continuation in 2.3, Step 1. -/
lemma upperEnergyResponse_analytic (f : Flux) (z : ℂ) (hz : 0 < z.im) :
    AnalyticAt ℂ (upperEnergyResponse f) z := by
  classical
  let I := {a : ℂ // a ∈ (complexLevel f z).roots.toFinset}
  obtain ⟨e, he, heq⟩ := all_energy_root_charts f z (complexLevel_separable f z hz.ne')
  have hsign : ∀ᶠ t in 𝓝 z, ∀ i : I, (0 < (e i t).im ↔ 0 < (i:ℂ).im) := by
    apply eventually_all.mpr
    intro i
    have hc := Complex.continuous_im.continuousAt.comp (he i).1.continuousAt
    have hc' : Tendsto (fun t => (e i t).im) (𝓝 z) (𝓝 (i:ℂ).im) := by
      simpa only [Function.comp_def, (he i).2] using hc.tendsto
    have hn := complexLevel_root_nonreal f z hz.ne' i i.property
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · filter_upwards [hc'.eventually (isOpen_Iio.mem_nhds hneg)] with t ht
      exact iff_of_false (not_lt.mpr ht.le) (not_lt.mpr hneg.le)
    · filter_upwards [hc'.eventually (isOpen_Ioi.mem_nhds hpos)] with t ht
      exact iff_of_true ht hpos
  let J : Finset I := Finset.univ.filter (fun i => 0 < (i:ℂ).im)
  let H : ℂ → ℂ := fun t => 2*f.q*∑ i ∈ J, residueValue f (e i t)
  have hH : AnalyticAt ℂ H z := by
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_sum
    intro i _
    apply ((polynomial_eval_analyticAt ((P f).derivative.map Complex.ofRealHom)
      (e i z)).comp (he i).1).inv
    change ((P f).derivative.map Complex.ofRealHom).eval (e i z) ≠ 0
    rw [(he i).2]
    have hd := complexLevel_simple f z hz.ne' i
      ((mem_roots (complexLevel_ne_zero f z)).mp (Multiset.mem_toFinset.mp i.property))
    simpa only [complexLevel, derivative_sub, derivative_C, sub_zero, derivative_map] using hd
  apply hH.congr
  filter_upwards [heq, hsign] with t ht hs
  unfold upperEnergyResponse H
  congr 1
  rw [ht.2, Finset.filter_image, Finset.sum_image (fun i _ j _ hij => ht.1 hij)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, J, hs i]

end HarperSquare.ProveEdges
