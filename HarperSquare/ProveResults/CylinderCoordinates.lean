import HarperSquare.ProveResults.WalkIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

def cylinderY (k : ℝ) : ℝ := Real.log |rapidity k|
def positiveMomentum (y : ℝ) : ℝ := 2*Real.arctan (Real.exp (-y))

lemma positive_rapidity (k : ℝ) (hk : k ∈ Ioo 0 Real.pi) : 0 < rapidity k := by
  unfold rapidity
  apply div_pos
  · apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos, hk.1, hk.2]
  · apply Real.sin_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos, hk.1, hk.2]

lemma positiveMomentum_mem (y : ℝ) : positiveMomentum y ∈ Ioo 0 Real.pi := by
  have ha : 0 < Real.arctan (Real.exp (-y)) := by
    exact Real.arctan_pos.mpr (Real.exp_pos _)
  have hb := Real.arctan_lt_pi_div_two (Real.exp (-y))
  constructor <;> dsimp [positiveMomentum] <;> linarith

lemma positiveMomentum_rapidity (y : ℝ) : rapidity (positiveMomentum y) = Real.exp y := by
  have hv : Real.exp (-y) ≠ 0 := (Real.exp_pos _).ne'
  have hr : Real.sqrt (1+(Real.exp (-y))^2) ≠ 0 := by positivity
  unfold rapidity positiveMomentum
  rw [show 2*Real.arctan (Real.exp (-y))/2 = Real.arctan (Real.exp (-y)) by ring,
    Real.cos_arctan, Real.sin_arctan]
  calc
    _ = (Real.exp (-y))⁻¹ := by field_simp
    _ = Real.exp y := by rw [Real.exp_neg, inv_inv]

lemma cylinderY_positiveMomentum (y : ℝ) : cylinderY (positiveMomentum y) = y := by
  rw [cylinderY, positiveMomentum_rapidity, abs_of_pos (Real.exp_pos _), Real.log_exp]

lemma cylinderY_image : cylinderY '' Ioo 0 Real.pi = univ := by
  apply eq_univ_of_forall
  intro y
  exact ⟨positiveMomentum y, positiveMomentum_mem y, cylinderY_positiveMomentum y⟩

/-- Proposition B.2: dy = -dk/sin(k), on the positive-u half cylinder. -/
lemma cylinderY_hasDerivAt (k : ℝ) (hk : k ∈ Ioo 0 Real.pi) :
    HasDerivAt cylinderY (-1/Real.sin k) k :=
  StopProofs.rho_derivative k (Real.sin_pos_of_mem_Ioo hk).ne' (positive_rapidity k hk).ne'

lemma cylinderY_injective : InjOn cylinderY (Ioo 0 Real.pi) := by
  apply StrictAntiOn.injOn
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi)
  · intro k hk
    exact (cylinderY_hasDerivAt k hk).continuousAt.continuousWithinAt
  · intro k hk
    rw [interior_Ioo] at hk
    rw [(cylinderY_hasDerivAt k hk).deriv]
    exact div_neg_of_neg_of_pos (by norm_num) (Real.sin_pos_of_mem_Ioo hk)

lemma exp_cylinderY_positive (k : ℝ) (hk : k ∈ Ioo 0 Real.pi) :
    Real.exp (cylinderY k) = rapidity k := by
  rw [cylinderY, abs_of_pos (positive_rapidity k hk), Real.exp_log (positive_rapidity k hk)]

/-- The positive-cylinder change of variables in Proposition B.2. -/
lemma lintegral_cylinderY (h : ℝ → ℝ≥0∞) :
    (∫⁻ y, h y) = ∫⁻ k in Ioo 0 Real.pi,
      ENNReal.ofReal (|Real.sin k|⁻¹) * h (cylinderY k) := by
  have hh := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun k hk => (cylinderY_hasDerivAt k hk).hasDerivWithinAt) cylinderY_injective h
  rw [cylinderY_image, Measure.restrict_univ] at hh
  simpa only [abs_div, abs_neg, abs_one, one_div] using hh

end HarperSquare.ProveResults
