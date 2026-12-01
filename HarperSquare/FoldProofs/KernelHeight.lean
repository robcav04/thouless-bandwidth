import HarperSquare.Core
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

def heightKernel (lam x : ℝ) : ℝ := (1-x^2)/(1-lam*x)
def continuousFoldHeight (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ lam, heightKernel lam x ∂μ

theorem heightKernel_denominator (lam x : ℝ) (hl : lam ∈ band) (hx : x ∈ closedBand) :
    0 < 1-lam*x := by
  have hh : |lam*x| ≤ |lam| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)
  linarith [(abs_lt.mpr hl), le_abs_self (lam*x)]

theorem heightKernel_bound (lam x : ℝ) (hl : lam ∈ band) (hx : x ∈ closedBand) :
    |heightKernel lam x| ≤ 2 := by
  have hd := heightKernel_denominator lam x hl hx
  have hx2 : x^2 ≤ 1 := (sq_le_one_iff_abs_le_one x).mpr (abs_le.mpr hx)
  have hl2 : lam^2 < 1 := (sq_lt_one_iff_abs_lt_one lam).mpr (abs_lt.mpr hl)
  unfold heightKernel
  rw [abs_of_nonneg (div_nonneg (by linarith) hd.le), div_le_iff₀ hd]
  nlinarith [sq_nonneg (x-lam)]

theorem heightKernel_continuousOn (lam : ℝ) (hl : lam ∈ band) :
    ContinuousOn (heightKernel lam) closedBand := by
  unfold heightKernel
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx
  exact (heightKernel_denominator lam x hl hx).ne'

theorem continuousFoldHeight_continuousOn (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hs : μ bandᶜ=0) : ContinuousOn (continuousFoldHeight μ) closedBand := by
  have ha : ∀ᵐ lam ∂μ, lam ∈ band := mem_ae_iff.mpr hs
  apply continuousOn_of_dominated (bound := fun _ => (2:ℝ))
  · intro x _
    exact (by unfold heightKernel; fun_prop : Measurable (fun lam => heightKernel lam x)).aestronglyMeasurable
  · intro x hx
    filter_upwards [ha] with lam hl
    simpa only [Real.norm_eq_abs] using heightKernel_bound lam x hl hx
  · exact integrable_const 2
  · exact ha.mono fun lam hl => heightKernel_continuousOn lam hl

theorem continuousFoldHeight_endpoints (μ : Measure ℝ) :
    continuousFoldHeight μ (-1)=0 ∧ continuousFoldHeight μ 1=0 := by
  simp [continuousFoldHeight, heightKernel]

theorem continuousFoldHeight_eq_weighted (μ : Measure ℝ) (x : ℝ) (hx : x ∈ band) :
    continuousFoldHeight μ x=Real.sqrt (1-x^2)*foldTransform μ x := by
  have hn : 0 ≤ 1-x^2 := by nlinarith [(sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)]
  rw [continuousFoldHeight, foldTransform, ← mul_assoc, ← pow_two, Real.sq_sqrt hn,
    ← integral_const_mul]
  rfl

end HarperSquare.FoldProofs
