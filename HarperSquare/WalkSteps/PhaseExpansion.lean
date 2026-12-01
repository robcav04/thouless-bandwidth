import HarperSquare.WalkSteps.JointSlope
import Mathlib.Analysis.Asymptotics.Lemmas

/-! Proposition 3.1: the analytic first-order phase derivative has
an O(k²) remainder. Dividing that expansion by k gives the stopped limit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Filter Asymptotics
namespace HarperSquare.WalkSteps

lemma analytic_linear_remainder (A : ℝ → ℂ) (a : ℂ)
    (hA : AnalyticAt ℝ A 0) (h0 : A 0=0) (hd : HasDerivAt A a 0) :
    (fun k => A k-(k:ℂ)*a) =O[𝓝 (0:ℝ)] (fun k => ‖k‖^2) := by
  obtain ⟨p,hp⟩ := hA
  have h1 (k : ℝ) : p 1 (fun _ => k)=(k:ℂ)*a := by
    calc
      _ = continuousMultilinearCurryFin1 ℝ ℝ ℂ (p 1) k :=
        (continuousMultilinearCurryFin1_apply _ _).symm
      _ = fderiv ℝ A 0 k := by rw [hp.fderiv_eq]
      _ = k • deriv A 0 := fderiv_eq_smul_deriv k
      _ = (k:ℂ)*a := by rw [hd.deriv]; simp only [Complex.real_smul]
  simpa only [zero_add,FormalMultilinearSeries.partialSum,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,hp.coeff_zero,h0,h1] using hp.isBigO_sub_partialSum_pow 2

lemma linear_expansion_limit (A : ℝ → ℂ) (a : ℂ)
    (hR : (fun k => A k-(k:ℂ)*a) =O[𝓝 (0:ℝ)] (fun k => ‖k‖^2)) :
    Tendsto (fun k : ℝ => (k:ℂ)⁻¹*A k) (𝓝[≠] (0:ℝ)) (𝓝 a) := by
  have hsmall := hR.trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id (E' := ℝ) (by decide : 1<2))
  have hl := hsmall.tendsto_inv_smul_nhds_zero
  have hl' : Tendsto (fun k : ℝ => (k:ℂ)⁻¹*(A k-(k:ℂ)*a)+a)
      (𝓝[≠] (0:ℝ)) (𝓝 a) := by
    simpa only [Complex.real_smul,Complex.ofReal_inv,zero_add] using
      (hl.mono_left nhdsWithin_le_nhds).add_const a
  apply hl'.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk0 : (k:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hk
  field_simp [hk0]
  <;> ring

lemma analytic_remainder_of_scaled_limit (A : ℝ → ℂ) (a : ℂ)
    (hA : AnalyticAt ℝ A 0) (h0 : A 0=0)
    (hl : Tendsto (fun k : ℝ => (k:ℂ)⁻¹*A k) (𝓝[≠] (0:ℝ)) (𝓝 a)) :
    (fun k => A k-(k:ℂ)*a) =O[𝓝 (0:ℝ)] (fun k => ‖k‖^2) := by
  have hd := hA.differentiableAt.hasDerivAt
  have hl' : Tendsto (fun k : ℝ => (k:ℂ)⁻¹*A k)
      (𝓝[≠] (0:ℝ)) (𝓝 (deriv A 0)) := by
    convert hd.tendsto_slope using 1
    funext k
    simp only [slope_def_module,sub_zero,h0,Complex.real_smul,Complex.ofReal_inv]
  have he : deriv A 0=a := tendsto_nhds_unique hl' hl
  rw [he] at hd
  exact analytic_linear_remainder A a hA h0 hd

end HarperSquare.WalkSteps
