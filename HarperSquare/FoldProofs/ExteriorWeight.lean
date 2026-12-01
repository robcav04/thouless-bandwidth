import HarperSquare.FoldProofs.Coarea
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section
open scoped Topology
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.FoldProofs

theorem density_integrableOn_Icc (f : Flux) (hdeg : (P f).natDegree=f.q) (a b : ℝ) :
    IntegrableOn (g f) (Icc a b) := by
  classical
  let Φ : ℝ → ℝ := (Icc a b).indicator (fun _ => 1)
  let K : Set ℝ := (P f).eval ⁻¹' Icc (4*a) (4*b)
  have hd : 0 < (P f).degree := natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; exact f.q_pos)
  have hK : IsCompact K := ((P f).isProperMap_eval hd).isCompact_preimage isCompact_Icc
  have hΦ : Measurable Φ := measurable_const.indicator measurableSet_Icc
  have he : (fun E => Φ ((P f).eval E/4)) = K.indicator (fun _ => 1) := by
    funext E
    have hm : (P f).eval E/4 ∈ Icc a b ↔ E ∈ K := by
      simp only [K, mem_preimage, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    simp only [Φ, indicator_apply, hm]
  have hi : Integrable (fun E => Φ ((P f).eval E/4)) := by
    rw [he, integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const hK.measure_lt_top.ne
  have hh := measurable_coarea_integrable f hdeg Φ hΦ hi
  have he' : (fun x => Φ x*g f x) = (Icc a b).indicator (g f) := by
    funext x
    by_cases hx : x ∈ Icc a b <;> simp [Φ, hx]
  rw [he', integrable_indicator_iff measurableSet_Icc] at hh
  exact hh

def exteriorWeight (s : ℝ) : ℝ := (|s| * Real.sqrt (s^2-1))⁻¹

theorem exteriorWeight_nonneg (s : ℝ) : 0 ≤ exteriorWeight s := by
  unfold exteriorWeight
  positivity

theorem reciprocal_band_image :
    (fun lam : ℝ => lam⁻¹) '' {lam | 0 < |lam| ∧ |lam| < 1} = exterior := by
  ext x
  constructor
  · rintro ⟨lam, hlam, rfl⟩
    change 1 < |lam⁻¹|
    rw [abs_inv]
    exact (one_lt_inv₀ hlam.1).mpr hlam.2
  · intro hx
    change 1 < |x| at hx
    refine ⟨x⁻¹, ?_, inv_inv x⟩
    change 0 < |x⁻¹| ∧ |x⁻¹| < 1
    rw [abs_inv]
    exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hx⟩

theorem reciprocal_exteriorWeight (lam : ℝ) (hl : 0 < |lam| ∧ |lam| < 1) :
    |(-(lam^2)⁻¹)| * exteriorWeight lam⁻¹ = (Real.sqrt (1-lam^2))⁻¹ := by
  have hl0 : lam ≠ 0 := abs_pos.mp hl.1
  have hs : 0 < 1-lam^2 := by nlinarith [(sq_lt_one_iff_abs_lt_one lam).mpr hl.2]
  have he : (lam⁻¹)^2-1=(1-lam^2)/lam^2 := by field_simp
  rw [exteriorWeight, he, Real.sqrt_div hs.le, Real.sqrt_sq_eq_abs,
    abs_inv, abs_neg, abs_inv, abs_of_nonneg (sq_nonneg _)]
  field_simp [hl0, abs_ne_zero.mpr hl0, (Real.sqrt_pos.mpr hs).ne']
  rw [sq_abs]

theorem exteriorWeight_integrable : IntegrableOn exteriorWeight exterior := by
  let S : Set ℝ := {lam : ℝ | 0 < |lam| ∧ |lam| < 1}
  have hS : MeasurableSet S := by dsimp [S]; measurability
  have hi0 : IntervalIntegrable (fun lam : ℝ => (Real.sqrt (1-lam^2))⁻¹) volume (-1) 1 := by
    simpa only [Real.sqrt_inv] using Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv
  have hi : IntegrableOn (fun lam : ℝ => (Real.sqrt (1-lam^2))⁻¹) S := by
    apply hi0.1.mono_set
    intro lam (hl : 0 < |lam| ∧ |lam| < 1)
    exact ⟨(abs_lt.mp hl.2).1, (abs_lt.mp hl.2).2.le⟩
  have hj : IntegrableOn (fun lam : ℝ => |(-(lam^2)⁻¹)| * exteriorWeight lam⁻¹) S :=
    hi.congr_fun (fun lam hl => (reciprocal_exteriorWeight lam hl).symm) hS
  have hh := integrableOn_image_iff_integrableOn_abs_deriv_smul hS
    (f := fun lam : ℝ => lam⁻¹) (f' := fun lam => -(lam^2)⁻¹)
    (fun lam hlam => (hasDerivAt_inv (abs_pos.mp hlam.1)).hasDerivWithinAt)
    (fun a _ b _ hab => inv_injective hab) exteriorWeight
  rw [show (fun lam : ℝ => lam⁻¹) '' S = exterior from reciprocal_band_image] at hh
  exact hh.mpr hj

end HarperSquare.FoldProofs
