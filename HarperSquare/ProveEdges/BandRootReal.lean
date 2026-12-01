import HarperSquare.ProveEdges.BandBoundaryGerm
import HarperSquare.Core

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Complex ComplexOrder Set Filter
namespace HarperSquare.ProveEdges

/-- Real gap boundary value of the branch R_B: 9.2, Step 2a. -/
lemma bandRoot_real_exterior (s : ℝ) (hs : 1 < |s|) :
    bandRoot (s:ℂ) = ((realSign s*Real.sqrt (s^2-1):ℝ):ℂ) := by
  have hsn : s ≠ 0 := by intro he; subst s; norm_num at hs
  have hsq : 0 < s^2-1 := by
    have hh := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1) (abs_nonneg s)).mpr hs
    rw [sq_abs] at hh
    nlinarith
  have he : 1-(s⁻¹)^2 = (s^2-1)/s^2 := by field_simp; <;> ring
  have hp : 0 < 1-(s⁻¹)^2 := by rw [he]; exact div_pos hsq (sq_pos_of_ne_zero hsn)
  have harg : (1:ℂ)-((s:ℂ)⁻¹)^2 = ((1-(s⁻¹)^2:ℝ):ℂ) := by push_cast; rfl
  have hreal : bandRoot (s:ℂ) = ((s*Real.sqrt (1-(s⁻¹)^2):ℝ):ℂ) := by
    rw [bandRoot, harg, Complex.sqrt_of_nonneg (by exact_mod_cast hp.le), Complex.ofReal_re,
      Complex.ofReal_mul]
  rw [hreal]
  congr 1
  rw [he, Real.sqrt_div hsq.le, Real.sqrt_sq_eq_abs]
  by_cases hsp : 0 < s
  · rw [realSign, if_pos hsp, abs_of_pos hsp]
    field_simp
    <;> ring
  · have hsm : s < 0 := lt_of_le_of_ne (le_of_not_gt hsp) hsn
    rw [realSign, if_neg hsp, if_pos hsm, abs_of_neg hsm]
    field_simp
    <;> ring

end HarperSquare.ProveEdges
