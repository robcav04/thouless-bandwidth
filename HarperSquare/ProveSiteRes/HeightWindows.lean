import HarperSquare.ProveSiteRes.HeightProperties
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

def scaledHeight (x : ℝ) : ℝ := height (4*x)
def heightWindow (J : Set ℝ) : Set ℝ := closedBand ∩ scaledHeight ⁻¹' J
def positiveHeightWindow (J : Set ℝ) : Set ℝ := Ioo (0:ℝ) 1 ∩ scaledHeight ⁻¹' J

theorem scaled_height_continuous : Continuous scaledHeight :=
  height_continuous.comp (by fun_prop)

theorem scaled_height_derivative (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt scaledHeight (M x) x := by
  have hh := (height_hasDerivAt (4*x) (by linarith [hx.1]) (by linarith [hx.2])).comp x
    ((hasDerivAt_id x).const_mul 4)
  change HasDerivAt scaledHeight ((M (4*x/4)/4)*(4*1)) x at hh
  simpa only [mul_one,mul_div_cancel_left₀ x (by norm_num : (4:ℝ) ≠ 0),
    div_mul_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] using hh

theorem scaled_height_strictMono : StrictMonoOn scaledHeight (Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (0:ℝ) 1) scaled_height_continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (scaled_height_derivative x hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact reference_positive x ⟨by linarith [hx.1],hx.2⟩

theorem scaled_height_image : scaledHeight '' Ioo (0:ℝ) 1 = Ioo 0 (4*catalan/Real.pi) := by
  have hh := scaled_height_continuous.continuousOn.image_Ioo_of_strictMonoOn
    (by norm_num : (0:ℝ) ≤ 1) scaled_height_strictMono
  simpa only [scaledHeight,mul_zero,mul_one,height_zero,height_edge] using hh

theorem positive_height_window_interval (J : Set ℝ) (hJ : OrdConnected J) :
    OrdConnected (positiveHeightWindow J) := by
  constructor
  intro a ha b hb x hx
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le ha.1.1 hx.1,lt_of_le_of_lt hx.2 hb.1.2⟩
  refine ⟨hx',hJ.out ha.2 hb.2 ?_⟩
  exact ⟨scaled_height_strictMono.monotoneOn (Ioo_subset_Icc_self ha.1)
    (Ioo_subset_Icc_self hx') hx.1,
    scaled_height_strictMono.monotoneOn (Ioo_subset_Icc_self hx')
      (Ioo_subset_Icc_self hb.1) hx.2⟩

/-- A.2 Step 3: on the positive half-band the inverse-height window
is an interval. The strict height coordinate and FTC change of variable
give one unit of its height length for the density M(x) dx. Null endpoint
sets retain every original open or half-open convention of J. -/
theorem positive_height_window_mass (J : Set ℝ) (hJ : OrdConnected J)
    (hsub : J ⊆ Icc 0 (4*catalan/Real.pi)) :
    (∫ x in positiveHeightWindow J, M x) = (volume J).toReal := by
  have hs := (positive_height_window_interval J hJ).measurableSet
  have hi : Set.InjOn scaledHeight (positiveHeightWindow J) :=
    scaled_height_strictMono.injOn.mono (fun x hx => Ioo_subset_Icc_self hx.1)
  have hj := integral_image_eq_integral_abs_deriv_smul hs
    (f := scaledHeight) (f' := M)
    (fun x hx => (scaled_height_derivative x hx.1).hasDerivWithinAt) hi (fun _ : ℝ => (1:ℝ))
  have he : scaledHeight '' positiveHeightWindow J = Ioo 0 (4*catalan/Real.pi) ∩ J := by
    rw [positiveHeightWindow,image_inter_preimage,scaled_height_image]
  have hae : Ioo 0 (4*catalan/Real.pi) ∩ J =ᵐ[volume] J := by
    have hz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by apply ae_iff.mpr; simp
    have he : ∀ᵐ x : ℝ ∂volume, x ≠ 4*catalan/Real.pi := by apply ae_iff.mpr; simp
    filter_upwards [hz,he] with x hx0 hxe
    apply propext
    constructor
    · exact fun hx => hx.2
    · intro hx
      have hb := hsub hx
      exact ⟨⟨lt_of_le_of_ne hb.1 hx0.symm,lt_of_le_of_ne hb.2 hxe⟩,hx⟩
  rw [he] at hj
  simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_one] at hj
  rw [measure_congr hae] at hj
  have hr : (∫ x in positiveHeightWindow J, |M x|) = ∫ x in positiveHeightWindow J, M x := by
    apply setIntegral_congr_fun hs
    intro x _
    exact abs_of_nonneg (FoldProofs.reference_nonnegative x)
  exact hr.symm.trans hj.symm

theorem height_window_measurable (J : Set ℝ) (hJ : MeasurableSet J) :
    MeasurableSet (heightWindow J) :=
  measurableSet_Icc.inter (scaled_height_continuous.measurable hJ)

theorem scaled_height_even (x : ℝ) : scaledHeight (-x) = scaledHeight x := by
  simp only [scaledHeight,mul_neg,height_even]

/-- A.2 Step 3: the two inverse-height intervals are reflections.
Their only omitted points are the centre and the two endpoints, all
Lebesgue null. Each half contributes Leb(J) in the x-density M. -/
theorem height_window_mass (J : Set ℝ) (hJ : OrdConnected J)
    (hsub : J ⊆ Icc 0 (4*catalan/Real.pi)) :
    (∫ x in heightWindow J, M x) = 2*(volume J).toReal := by
  let S := positiveHeightWindow J
  let T : Set ℝ := Neg.neg ⁻¹' S
  have hS : MeasurableSet S := (positive_height_window_interval J hJ).measurableSet
  have hT : MeasurableSet T := hS.preimage measurable_neg
  have hSi : IntegrableOn M S := FoldProofs.reference_integrable_band.mono_set (by
    intro x hx; exact ⟨by linarith [hx.1.1],hx.1.2.le⟩)
  have hTi : IntegrableOn M T := FoldProofs.reference_integrable_band.mono_set (by
    intro x hx; exact ⟨by linarith [hx.1.2],by linarith [hx.1.1]⟩)
  have hdis : Disjoint S T := Set.disjoint_left.mpr (by
    intro x hx hx'; have h1 := hx.1.1; have h2 := hx'.1.1; linarith)
  have hae : heightWindow J =ᵐ[volume] S ∪ T := by
    have hn : ∀ᵐ x : ℝ ∂volume, x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1 := by
      have h1 : ∀ᵐ x : ℝ ∂volume, x ≠ -1 := by apply ae_iff.mpr; simp
      have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by apply ae_iff.mpr; simp
      have h2 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by apply ae_iff.mpr; simp
      exact h1.and (h0.and h2)
    filter_upwards [hn] with x hx
    apply propext
    change (x ∈ closedBand ∧ scaledHeight x ∈ J) ↔
      (x ∈ Ioo (0:ℝ) 1 ∧ scaledHeight x ∈ J) ∨
        (-x ∈ Ioo (0:ℝ) 1 ∧ scaledHeight (-x) ∈ J)
    rw [scaled_height_even]
    unfold closedBand
    simp only [mem_Icc,mem_Ioo]
    constructor
    · rintro ⟨hxb,hxJ⟩
      rcases lt_or_gt_of_ne hx.2.1 with hn | hp
      · have hleft : -1 < x := lt_of_le_of_ne hxb.1 hx.1.symm
        exact Or.inr ⟨⟨by linarith,by linarith⟩,hxJ⟩
      · exact Or.inl ⟨⟨hp,lt_of_le_of_ne hxb.2 hx.2.2⟩,hxJ⟩
    · rintro (⟨hxb,hxJ⟩ | ⟨hxb,hxJ⟩) <;> exact ⟨⟨by linarith [hxb.1,hxb.2],by linarith [hxb.1,hxb.2]⟩,hxJ⟩
  have hreflect : (∫ x in T, M x) = ∫ x in S, M x := by
    have hh := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding M S
    simpa only [show (fun x : ℝ => M (-x)) = M by funext x; simp [M,K,delta]] using hh
  rw [setIntegral_congr_set hae,setIntegral_union hdis hT hSi hTi,hreflect]
  change (∫ x in positiveHeightWindow J, M x)+(∫ x in positiveHeightWindow J, M x) = _
  rw [positive_height_window_mass J hJ hsub]
  ring

end HarperSquare.ProveSiteRes
