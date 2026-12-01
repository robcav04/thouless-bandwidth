import HarperSquare.EdgeSteps.PrintedDiskMajorant
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Filter
namespace HarperSquare.EdgeSteps
open ProveResults

/-- The positive-displacement layer's Taylor continuation in the scaled
level. The vanished initial coefficients are omitted. -/
def continuedLayer (f : Flux) (m : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (4:ℂ)^(m+1+n)*layerTaylor f (m+1:ℕ) (m+1+n)*z^(m+1+n)

/-- These series are the actual holomorphic continuations of the
physical layers: the earlier common local extensions have these Taylor
coefficients and their initial coefficients vanish by displacement. -/
lemma continuedLayer_real_germ (f : Flux) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ∀ x : ℝ, |x| < ε →
      continuedLayer f m x = B f (m+1:ℕ) (4*x) := by
  obtain ⟨ε,hε,F,hF,hmatch,hsum,huniform⟩ := Preprint.local_complex_fourier f
  refine ⟨ε,hε,?_⟩
  intro m x hx
  let l : ℤ := (m+1:ℕ)
  have he : (fun y : ℝ => F l y) =ᶠ[𝓝[≠] (0:ℝ)] (fun y => B f l (4*y)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Set.Ioo (-ε) ε by constructor <;> linarith))] with y hy
    exact hmatch l y (abs_lt.mpr hy)
  have hc (n : ℕ) : diskCoefficient (F l) n = (4:ℂ)^n*layerTaylor f l n := by
    have hh := Preprint.complex_extension_taylor _ (F l) (hF l 0 (by simpa using hε))
      (Preprint.scaled_layer_continuous_zero f l) he n
    have hco : diskCoefficient (F l) n = complexCoeff (F l) n := by
      unfold diskCoefficient complexCoeff
      ring
    rw [hco,← hh]
    exact Preprint.scaledLayerTaylor_eq_four_pow f l n
  have ht := Complex.hasSum_taylorSeries_on_ball (hF l).differentiableOn
    (show (x:ℂ) ∈ Metric.ball 0 ε by simpa using hx)
  have ht' : HasSum (fun n : ℕ => (4:ℂ)^n*layerTaylor f l n*(x:ℂ)^n) (F l x) := by
    convert ht using 1
    funext n
    rw [← hc]
    simp only [diskCoefficient,sub_zero,smul_eq_mul]
    ring
  have hprefix : ∑ n ∈ Finset.range (m+1), (4:ℂ)^n*layerTaylor f l n*(x:ℂ)^n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hzero : layerTaylor f l n = 0 := section7_measurements.support f l n (by
      rintro ⟨j,hj⟩
      have hn' := Finset.mem_range.mp hn
      dsimp [l] at hj
      omega)
    simp only [hzero,mul_zero,zero_mul]
  have htail := (hasSum_nat_add_iff' (m+1)).mpr ht'
  rw [hprefix,sub_zero] at htail
  have hv : continuedLayer f m x = F l x := by
    simpa only [continuedLayer,Nat.add_comm] using htail.tsum_eq
  exact hv.trans (hmatch l x hx)

lemma layer_double_term_bound (f : Flux) (z : ℂ) (m n : ℕ) :
    ‖(4:ℂ)^(m+1+n)*layerTaylor f (m+1:ℕ) (m+1+n)*z^(m+1+n)‖ ≤
      (16/9:ℝ)*(4*‖z‖/(3*(f.q:ℝ)))^(m+1)*(16*Lambda f*‖z‖)^n := by
  have hb := section7_measurements.bound f (m+1:ℕ) (m+1+n) (by
    simpa only [Int.natAbs_natCast] using (Nat.le_add_right (m+1) n))
  simp only [Int.natAbs_natCast,Nat.add_sub_cancel_left] at hb
  rw [norm_mul,norm_mul,norm_pow,norm_pow]
  norm_num only [Complex.norm_ofNat]
  have hq : 0 < (f.q:ℝ) := by exact_mod_cast f.q_pos
  calc
    _ ≤ (4:ℝ)^(m+1+n)*((4/3:ℝ)^(m+1+n+2)*(12*Lambda f)^n/
        ((4:ℝ)^(m+1+n)*(f.q:ℝ)^(m+1)))*‖z‖^(m+1+n) := by gcongr
    _ = _ := by
      have he := double_majorant_term (f.q:ℝ) (Lambda f) ‖z‖ (m+1) n
      have h4 : (4:ℝ)^(m+1+n) ≠ 0 := by positivity
      field_simp at he ⊢
      nlinarith

lemma layer_double_summable (f : Flux) (z : ℂ)
    (hu : 4*‖z‖/(3*(f.q:ℝ)) < 1) (hv : 16*Lambda f*‖z‖ < 1) :
    Summable (fun p : ℕ × ℕ =>
      (4:ℂ)^(p.1+1+p.2)*layerTaylor f (p.1+1:ℕ) (p.1+1+p.2)*z^(p.1+1+p.2)) := by
  let u := 4*‖z‖/(3*(f.q:ℝ))
  let v := 16*Lambda f*‖z‖
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hv0 : 0 ≤ v := by dsimp [v]; have := Lambda_one_le f; positivity
  have hsU : Summable (fun n : ℕ => u^n) := (hasSum_geometric_of_norm_lt_one (by simpa only [Real.norm_eq_abs,abs_of_nonneg hu0] using hu)).summable
  have hsV : Summable (fun n : ℕ => v^n) := (hasSum_geometric_of_norm_lt_one (by simpa only [Real.norm_eq_abs,abs_of_nonneg hv0] using hv)).summable
  have hs : Summable (fun p : ℕ × ℕ => (16/9:ℝ)*(u^(p.1+1)*v^p.2)) :=
    (((summable_nat_add_iff 1).mpr hsU).mul_of_nonneg hsV
      (fun _ => pow_nonneg hu0 _) (fun _ => pow_nonneg hv0 _)).mul_left _
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
  intro p
  simpa only [u,v,mul_assoc] using layer_double_term_bound f z p.1 p.2

/-- Proposition 9.1 Step 2, the summed function identity on the complex
small disk. Absolute convergence permits the reindexing d=ell+n; the
finite diagonal is the earlier centre coefficient identity. -/
theorem complex_layer_sum (f : Flux) (Υ : ℂ → ℂ)
    (hΥ : AnalyticOnNhd ℂ Υ Preprint.slitPlane)
    (hreal : ∀ x ∈ band, Υ (x:ℂ) = (g f x:ℂ))
    (z : ℂ) (hz : ‖z‖ < 1)
    (hu : 4*‖z‖/(3*(f.q:ℝ)) < 1) (hv : 16*Lambda f*‖z‖ < 1) :
    Υ z-referenceLevel z = 2*∑' m : ℕ, continuedLayer f m z := by
  let a : ℕ × ℕ → ℂ := fun p =>
    (4:ℂ)^(p.1+1+p.2)*layerTaylor f (p.1+1:ℕ) (p.1+1+p.2)*z^(p.1+1+p.2)
  have hs : Summable a := layer_double_summable f z hu hv
  have hdiag : ∑' p : ℕ × ℕ, a p = ∑' d : ℕ, ∑ m ∈ Finset.range (d+1), a (m,d-m) := by
    rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq a]
    have hsig := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hs
    change (∑' c, (a ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) c) = _
    rw [hsig.tsum_sigma' (fun d => (hasSum_fintype _).summable)]
    apply tsum_congr
    intro d
    rw [tsum_fintype]
    change (∑ b : Finset.HasAntidiagonal.antidiagonal d, a (b:ℕ × ℕ)) = _
    rw [Finset.sum_coe_sort,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hcoef (d : ℕ) : diskCoefficient (Υ-referenceLevel) (d+1)*z^(d+1) =
      2*∑ m ∈ Finset.range (d+1), a (m,d-m) := by
    rw [levelDifference_coefficients f Υ hΥ hreal,
      centre_layer_sum prop7 mean_interface.mean section7_measurements f (d+1) (by omega)]
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    have hmd : m ≤ d := by have := Finset.mem_range.mp hm; omega
    dsimp [a]
    rw [show m+1+(d-m) = d+1 by omega]
    ring
  have hA : AnalyticOnNhd ℂ (Υ-referenceLevel) (Metric.ball 0 1) := by
    intro w hw
    have hn : ‖w‖ < 1 := by simpa using hw
    exact (hΥ w (Or.inr ((Complex.abs_re_le_norm w).trans_lt hn))).sub (referenceLevel_analytic w hw)
  have hzero : diskCoefficient (Υ-referenceLevel) 0 = 0 := by
    rw [levelDifference_coefficients f Υ hΥ hreal]
    have hm := (Preprint.reference_taylor_coefficients 0).2.2
    have hm0 : M 0 = 1 := by simpa [taylor] using hm
    simp [centreError,taylor,error,prop1_centre,hm0]
  have ht := (disk_hasSum (Υ-referenceLevel) hA z hz)
  have ht' : HasSum (fun d : ℕ => diskCoefficient (Υ-referenceLevel) (d+1)*z^(d+1))
      (Υ z-referenceLevel z) := by
    simpa only [Finset.sum_range_one,hzero,zero_mul,add_zero,zero_add,Pi.sub_apply,sub_zero] using
      (hasSum_nat_add_iff' 1).mpr ht
  rw [← ht'.tsum_eq]
  simp_rw [hcoef]
  rw [tsum_mul_left,← hdiag,hs.tsum_prod]
  rfl

end HarperSquare.EdgeSteps


