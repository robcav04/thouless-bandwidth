import HarperSquare.FoldProofs.LogBound
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

theorem reference_stronglyMeasurable : StronglyMeasurable M := by
  have hf : StronglyMeasurable (fun z : ℝ×ℝ => (delta z.1 z.2)⁻¹) := by
    unfold delta
    fun_prop
  have hi := hf.integral_prod_right' (ν := volume.restrict (Ioc 0 (Real.pi/2)))
  have hm : M=(fun x => (2/Real.pi)*∫ ψ in Ioc 0 (Real.pi/2), (delta x ψ)⁻¹) := by
    funext x
    rw [M,K,intervalIntegral.integral_of_le (by positivity)]
  rw [hm]
  exact stronglyMeasurable_const.mul hi

theorem reference_nonnegative (x : ℝ) : 0 ≤ M x := by
  apply mul_nonneg (by positivity : 0 ≤ 2/Real.pi)
  apply intervalIntegral.integral_nonneg_of_forall (by positivity : (0:ℝ) ≤ Real.pi/2)
  intro ψ
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem shifted_rpow_integrable (s : ℝ) (hs : -1 < s) :
    IntegrableOn (fun x : ℝ => (1-x)^s+(1+x)^s) closedBand := by
  have hi := intervalIntegral.intervalIntegrable_rpow' hs (a := (0:ℝ)) (b := 2)
  have hl : IntervalIntegrable (fun x : ℝ => (1-x)^s) volume (-1) 1 := by
    convert (hi.comp_sub_left 1).symm using 1 <;> norm_num
  have hr : IntervalIntegrable (fun x : ℝ => (1+x)^s) volume (-1) 1 := by
    convert hi.comp_add_right 1 using 1 <;> norm_num [add_comm]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp (hl.add hr)

theorem logarithmic_quarter_power_bound (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    1+|Real.log t| ≤ 5*t^(-1/4:ℝ) := by
  have hp : 1 ≤ t^(-1/4:ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (by norm_num)
  have hh := Real.neg_rpow_div_le_log ht.le (by norm_num : (0:ℝ)<1/4)
  rw [abs_of_nonpos (Real.log_nonpos ht.le ht1)]
  norm_num at hh
  linarith

def referenceDensity (lam : ℝ) : ℝ :=
  if |lam| < 1 then |lam| * M lam/(Real.pi*Real.sqrt (1-lam^2)) else 0

theorem referenceDensity_measurable : Measurable referenceDensity := by
  unfold referenceDensity
  exact Measurable.ite (by measurability)
    ((continuous_abs.measurable.mul reference_stronglyMeasurable.measurable).div (by fun_prop)) measurable_const

theorem referenceDensity_nonnegative (x : ℝ) : 0 ≤ referenceDensity x := by
  unfold referenceDensity
  split_ifs
  · exact div_nonneg (mul_nonneg (abs_nonneg _) (reference_nonnegative _))
      (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))
  · exact le_rfl

theorem referenceDensity_integrable : Integrable referenceDensity := by
  obtain ⟨C,hC,hlog⟩ := logarithmic_bound
  let B := 5*C/Real.pi
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hi := (shifted_rpow_integrable (-3/4) (by norm_num)).const_mul B
  have hib : IntegrableOn referenceDensity closedBand := by
    apply hi.mono' referenceDensity_measurable.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (referenceDensity_nonnegative x)]
    by_cases hxb : |x| < 1
    · let t := 1-|x|
      have ht : 0 < t := sub_pos.mpr hxb
      have ht1 : t ≤ 1 := by dsimp [t]; linarith [abs_nonneg x]
      have hM : M x ≤ 5*C*t^(-1/4:ℝ) := by
        have hh := (le_abs_self (M x)).trans (hlog x (abs_lt.mp hxb))
        have hb := mul_le_mul_of_nonneg_left (logarithmic_quarter_power_bound t ht ht1) hC.le
        dsimp [t] at hb
        nlinarith
      have hs : 0 < 1-x^2 := by nlinarith [(sq_lt_one_iff_abs_lt_one x).mpr hxb]
      have hxs : t ≤ 1-x^2 := by
        dsimp [t]
        nlinarith [sq_abs x,abs_nonneg x]
      have hsinv : (Real.sqrt (1-x^2))⁻¹ ≤ t^(-1/2:ℝ) := by
        rw [show (-1/2:ℝ)=-(1/2:ℝ) by norm_num,Real.rpow_neg ht.le,← Real.sqrt_eq_rpow]
        exact (inv_le_inv₀ (Real.sqrt_pos.mpr hs) (Real.sqrt_pos.mpr ht)).mpr (Real.sqrt_le_sqrt hxs)
      have hd : referenceDensity x ≤ (M x/Real.pi)*(Real.sqrt (1-x^2))⁻¹ := by
        rw [referenceDensity,ite_eq_left hxb]
        have hh : |x| * M x ≤ M x := mul_le_of_le_one_left (reference_nonnegative x) hxb.le
        have hh' := div_le_div_of_nonneg_right hh (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg (1-x^2)))
        convert hh' using 1 <;> ring
      have htB : t^(-3/4:ℝ) ≤ (1-x)^(-3/4:ℝ)+(1+x)^(-3/4:ℝ) := by
        by_cases hx0 : 0 ≤ x
        · dsimp [t]
          rw [abs_of_nonneg hx0]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (by linarith [hx.1]) _)
        · dsimp [t]
          rw [abs_of_neg (lt_of_not_ge hx0),sub_neg_eq_add]
          exact le_add_of_nonneg_left (Real.rpow_nonneg (by linarith [hx.2]) _)
      calc
        _ ≤ (M x/Real.pi)*(Real.sqrt (1-x^2))⁻¹ := hd
        _ ≤ (5*C*t^(-1/4:ℝ)/Real.pi)*t^(-1/2:ℝ) :=
          mul_le_mul (div_le_div_of_nonneg_right hM Real.pi_pos.le) hsinv
            (inv_nonneg.mpr (Real.sqrt_nonneg _)) (by positivity)
        _ = B*t^(-3/4:ℝ) := by
          dsimp [B]
          rw [show (5*C*t^(-1/4:ℝ)/Real.pi)*t^(-1/2:ℝ)=
            (5*C/Real.pi)*(t^(-1/4:ℝ)*t^(-1/2:ℝ)) by ring,← Real.rpow_add ht]
          norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left htB hB
    · simp only [referenceDensity,ite_eq_right hxb]
      exact mul_nonneg hB (add_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _)
        (Real.rpow_nonneg (by linarith [hx.1]) _))
  have he : closedBand.indicator referenceDensity=referenceDensity := by
    funext x
    by_cases hx : x ∈ closedBand
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have hh : ¬ |x| < 1 := fun h => hx ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
      simp only [referenceDensity,ite_eq_right hh]
  rw [← he]
  exact (integrable_indicator_iff measurableSet_Icc).mpr hib

end HarperSquare.FoldProofs
