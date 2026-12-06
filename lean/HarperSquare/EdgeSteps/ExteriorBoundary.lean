import HarperSquare.EdgeSteps.ExteriorBoundaryResidues

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Polynomial Filter Set
namespace HarperSquare.EdgeSteps
open ProveEdges
attribute [local instance] Classical.propDecidable

/-- Continue each simple energy root at a regular real level. Roots
already above the axis remain above it; real roots enter the upper
half-plane precisely when their real derivative is positive. This is
Proposition 2.3's root argument used in the readout after Proposition 9.4. -/
lemma regular_upper_boundary_chart (f : Flux) (x : ℝ)
    (hx : ∀ E ∈ levelRoots f x, (P f).derivative.eval E ≠ 0) :
    ∃ H : ℂ → ℂ, ContinuousAt H (x:ℂ) ∧
      H x = 2*f.q*∑ a ∈ (complexLevel f (x:ℂ)).roots.toFinset.filter
        (boundarySelected f), residueValue f a ∧
      ∀ᶠ t in 𝓝 (x:ℂ), 0 < t.im → H t = upperEnergyResponse f t := by
  classical
  let I := {a : ℂ // a ∈ (complexLevel f (x:ℂ)).roots.toFinset}
  have hsep := regular_level_separable f x hx
  obtain ⟨e,he,hroots⟩ := all_energy_root_charts f x hsep
  let J : Finset I := Finset.univ.filter (fun i => boundarySelected f i)
  let H : ℂ → ℂ := fun t => 2*f.q*∑ i ∈ J, residueValue f (e i t)
  have hd (i : I) : ((P f).derivative.map Complex.ofRealHom).eval (i:ℂ) ≠ 0 := by
    have hr := (mem_roots (complexLevel_ne_zero f _)).mp (Multiset.mem_toFinset.mp i.property)
    have hh := hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (by simpa only [eval₂_id,Polynomial.IsRoot] using hr)
    simpa only [eval₂_id,complexLevel,derivative_sub,derivative_C,sub_zero,derivative_map] using hh
  have hH : AnalyticAt ℂ H (x:ℂ) := by
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_sum
    intro i _
    apply ((polynomial_eval_analyticAt ((P f).derivative.map Complex.ofRealHom)
      (e i x)).comp (he i).1).inv
    simpa only [Function.comp_def,(he i).2] using hd i
  refine ⟨H,hH.continuousAt,?_,?_⟩
  · unfold H
    simp_rw [(he _).2]
    congr 1
    exact (root_chart_filtered_sum (complexLevel f (x:ℂ)) (fun i : I => (i:ℂ))
      (fun i j h => Subtype.ext h) (by ext a; simp [I]) (boundarySelected f) J
      (fun i => by simp [J]) (residueValue f)).symm
  · have hsign : ∀ᶠ t in 𝓝 (x:ℂ), ∀ i : I,
        0 < t.im → (0 < (e i t).im ↔ boundarySelected f i) := by
      apply eventually_all.mpr
      intro i
      have him := Complex.continuous_im.continuousAt.comp (he i).1.continuousAt
      by_cases hzero : (i:ℂ).im = 0
      · have hc : ((i:ℂ).re:ℂ) = i := by apply Complex.ext <;> simp [hzero]
        have hdn : polynomialImSlope (P f) (i:ℂ) ≠ 0 := by
          rw [← hc,polynomialImSlope_real]
          intro hz
          apply hd i
          rw [← hc]
          calc
            _ = (((P f).derivative.eval (i:ℂ).re:ℝ):ℂ) :=
              Polynomial.eval_map_apply Complex.ofRealHom (i:ℂ).re
            _ = 0 := by rw [hz,Complex.ofReal_zero]
        have hs := (polynomialImSlope_continuous (P f)).continuousAt.comp (he i).1.continuousAt
        have hse : ∀ᶠ t in 𝓝 (x:ℂ),
            (0 < polynomialImSlope (P f) (e i t) ↔ 0 < polynomialImSlope (P f) i) := by
          rcases hdn.lt_or_gt with hn|hp
          · filter_upwards [hs.eventually_lt_const (by simpa only [Function.comp_def,(he i).2] using hn)] with t ht
            exact iff_of_false (not_lt.mpr ht.le) (not_lt.mpr hn.le)
          · filter_upwards [hs.eventually_const_lt (by simpa only [Function.comp_def,(he i).2] using hp)] with t ht
            exact iff_of_true ht hp
        filter_upwards [hse,hroots] with t ht hrt hup
        have hr : (complexLevel f t).eval (e i t) = 0 := by
          apply (mem_roots (complexLevel_ne_zero f _)).mp
          apply Multiset.mem_toFinset.mp
          rw [hrt.2]
          exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
        have hh : 4*t.im = (e i t).im*polynomialImSlope (P f) (e i t) := by
          have hh := congrArg Complex.im (sub_eq_zero.mp (show
            ((P f).map Complex.ofRealHom).eval (e i t)-4*t = 0 by
              simpa only [complexLevel,eval_sub,eval_C] using hr))
          rw [polynomial_im_eq_slope] at hh
          simpa using hh.symm
        simp only [boundarySelected,hzero,lt_self_iff_false,false_or,true_and]
        rw [← ht]
        constructor <;> intro hp <;> by_contra hn
        · nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt hn)]
        · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hp.le]
      · rcases lt_or_gt_of_ne hzero with hn|hp
        · filter_upwards [him.eventually_lt_const (by simpa only [Function.comp_def,(he i).2] using hn)] with t ht hup
          change (e i t).im < 0 at ht
          simp [boundarySelected,hn,hn.ne,not_lt.mpr hn.le,not_lt.mpr ht.le]
        · filter_upwards [him.eventually_const_lt (by simpa only [Function.comp_def,(he i).2] using hp)] with t ht hup
          change 0 < (e i t).im at ht
          simp [boundarySelected,hp,ht]
    filter_upwards [hroots,hsign] with t ht hs hup
    unfold H upperEnergyResponse
    congr 1
    exact (root_chart_filtered_sum _ _ ht.1 ht.2 _ J
      (fun i => by simpa only [J,Finset.mem_filter,Finset.mem_univ,true_and] using (hs i hup).symm)
      (residueValue f)).symm

/-- The finite-flux exterior real boundary readout following Proposition
9.4. The limit is taken through the upper half-plane, at any regular
real level; in particular it applies to 1/lam on the exterior cuts. -/
theorem positiveResponse_regular_real_limit (f : Flux) (x : ℝ)
    (hx : ∀ E ∈ levelRoots f x, (P f).derivative.eval E ≠ 0) :
    Tendsto (fun z : ℂ => (positiveResponse f z).re)
      (𝓝[{z : ℂ | 0 < z.im}] (x:ℂ)) (𝓝 (g f x)) := by
  by_cases hq : f.q = 1
  · simpa only [positiveResponse,if_pos hq,Complex.one_re,period_one_density f hq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℂ => (1:ℝ))
        (𝓝[{z : ℂ | 0 < z.im}] (x:ℂ)) (𝓝 1))
  · have hq' : 1 < f.q := by have := f.q_pos; omega
    obtain ⟨H,hH,h0,hchart⟩ := regular_upper_boundary_chart f x hx
    have ht : Tendsto (fun z : ℂ => (H z).re)
        (𝓝[{z : ℂ | 0 < z.im}] (x:ℂ)) (𝓝 (H (x:ℂ)).re) :=
      (Complex.continuous_re.continuousAt.comp hH).tendsto.mono_left nhdsWithin_le_nhds
    rw [h0,regular_boundary_residue f hq' x hx] at ht
    apply ht.congr'
    filter_upwards [hchart.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hup
    rw [hz hup]
    simp only [positiveResponse,if_neg hq,continuedEnergyResponse_upper f z hup]

/-- The exterior reciprocal-coordinate readout printed after Proposition
9.4, away from critical values. -/
theorem finite_flux_exterior_real_limit (f : Flux) (lam : ℝ)
    (hlam : 0 < |lam| ∧ |lam| < 1)
    (hregular : ∀ E ∈ levelRoots f (1/lam), (P f).derivative.eval E ≠ 0) :
    Tendsto (fun z : ℂ => (positiveResponse f z).re)
      (𝓝[{z : ℂ | 0 < z.im}] ((1/lam:ℝ):ℂ)) (𝓝 (g f (1/lam))) :=
  positiveResponse_regular_real_limit f (1/lam) hregular

end HarperSquare.EdgeSteps
