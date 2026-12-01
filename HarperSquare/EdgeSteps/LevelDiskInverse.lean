import HarperSquare.ProveResults.RateComplex
import HarperSquare.ProveEdges.Schwarz

noncomputable section
open scoped Topology
open Complex Set
namespace HarperSquare.EdgeSteps
open ProveResults

lemma slit_ne_one (z : ℂ) (hz : z ∈ Preprint.slitPlane) : z ≠ 1 := by
  rintro rfl
  rcases hz with h | h <;> norm_num at h

lemma slit_cayley_argument (z : ℂ) (hz : z ∈ Preprint.slitPlane) :
    (1+z)/(1-z) ∈ Complex.slitPlane := by
  have hd : 1-z ≠ 0 := fun h => slit_ne_one z hz (sub_eq_zero.mp h).symm
  have hn : 0 < Complex.normSq (1-z) := Complex.normSq_pos.mpr hd
  have hi : (((1+z)/(1-z)):ℂ).im = 2*z.im/Complex.normSq (1-z) := by
    rw [Complex.div_im]
    congr 1
    simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im]
    ring
  change 0 < (((1+z)/(1-z)):ℂ).re ∨ (((1+z)/(1-z)):ℂ).im ≠ 0
  rcases hz with him | hre
  · right
    rw [hi]
    exact div_ne_zero (mul_ne_zero (by norm_num) him) hn.ne'
  · by_cases him : z.im = 0
    · left
      rw [Complex.div_re,← add_div]
      apply div_pos _ hn
      simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.one_re,Complex.one_im,him]
      have hs := (sq_lt_one_iff_abs_lt_one z.re).mpr hre
      nlinarith
    · right
      rw [hi]
      exact div_ne_zero (mul_ne_zero (by norm_num) him) hn.ne'

def levelDiskInverse (z : ℂ) : ℂ :=
  (Complex.sqrt ((1+z)/(1-z))-1)/(Complex.sqrt ((1+z)/(1-z))+1)

lemma levelDiskInverse_mem (z : ℂ) (hz : z ∈ Preprint.slitPlane) :
    ‖levelDiskInverse z‖ < 1 := by
  let w := Complex.sqrt ((1+z)/(1-z))
  have hw : 0 < w.re := sqrt_re_positive_on_slit _ (slit_cayley_argument z hz)
  have hd : w+1 ≠ 0 := by intro he; have := congrArg Complex.re he; simp at this; linarith
  change ‖(w-1)/(w+1)‖ < 1
  rw [norm_div,div_lt_one (norm_pos_iff.mpr hd)]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
  nlinarith

/-- The inverse and its Cayley square root, asserted in the introduction
to Proposition 9.1. -/
lemma levelDiskInverse_right (z : ℂ) (hz : z ∈ Preprint.slitPlane) :
    complexDiskLevel (levelDiskInverse z) = z := by
  let w := Complex.sqrt ((1+z)/(1-z))
  have hw : 0 < w.re := sqrt_re_positive_on_slit _ (slit_cayley_argument z hz)
  have hd : w+1 ≠ 0 := by intro he; have := congrArg Complex.re he; simp at this; linarith
  have hzden : 1-z ≠ 0 := fun h => slit_ne_one z hz (sub_eq_zero.mp h).symm
  have hw2 : w^2 = (1+z)/(1-z) :=
    Complex.cpow_nat_inv_pow _ (by decide : (2:ℕ) ≠ 0)
  have hwrel : w^2*(1-z) = 1+z := (eq_div_iff hzden).mp hw2
  have hdd : 1+((w-1)/(w+1))^2 ≠ 0 :=
    complexDiskLevel_denominator _ (levelDiskInverse_mem z hz)
  change 2*((w-1)/(w+1))/(1+((w-1)/(w+1))^2) = z
  apply (div_eq_iff hdd).mpr
  field_simp [hd]
  linear_combination 2*hwrel

lemma complexDiskLevel_injective :
    InjOn complexDiskLevel (Metric.ball (0:ℂ) 1) := by
  intro d hd e he hde
  have hd' : ‖d‖ < 1 := by simpa using hd
  have he' : ‖e‖ < 1 := by simpa using he
  have hmul : d*e ≠ 1 := by
    intro hh
    have hn : ‖d*e‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg d) he'.le).trans_lt hd'
    simp [hh] at hn
  have hh := (div_eq_div_iff (complexDiskLevel_denominator d hd')
    (complexDiskLevel_denominator e he')).mp hde
  have hf : (d-e)*(1-d*e) = 0 := by linear_combination hh/2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right
    (fun h => hmul (sub_eq_zero.mp h).symm))

lemma levelDiskInverse_left (d : ℂ) (hd : ‖d‖ < 1) :
    levelDiskInverse (complexDiskLevel d) = d := by
  have hz := complexDiskLevel_slit d hd
  exact complexDiskLevel_injective (by simpa using levelDiskInverse_mem _ hz)
    (by simpa using hd) (levelDiskInverse_right _ hz)

/-- The displayed counterpart of the momentum Cayley coordinate in
the Section 9 introduction. -/
lemma level_disk_cayley (d : ℂ) (hd : ‖d‖ < 1) :
    Complex.sqrt ((1+complexDiskLevel d)/(1-complexDiskLevel d)) = (1+d)/(1-d) := by
  let w := Complex.sqrt ((1+complexDiskLevel d)/(1-complexDiskLevel d))
  have hp : 0 < w.re := sqrt_re_positive_on_slit _
    (slit_cayley_argument _ (complexDiskLevel_slit d hd))
  have hwp : w+1 ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp at hh
    linarith
  have hdm : 1-d ≠ 0 := ProveEdges.halfPlanePoint_den d hd
  have hleft : (w-1)/(w+1) = d := levelDiskInverse_left d hd
  have hrel : w-1 = d*(w+1) := (div_eq_iff hwp).mp hleft
  apply (eq_div_iff hdm).mpr
  linear_combination hrel

lemma levelDiskInverse_analytic :
    AnalyticOnNhd ℂ levelDiskInverse Preprint.slitPlane := by
  intro z hz
  have hd : 1-z ≠ 0 := fun h => slit_ne_one z hz (sub_eq_zero.mp h).symm
  have harg : AnalyticAt ℂ (fun z : ℂ => (1+z)/(1-z)) z :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hd
  have hs : AnalyticAt ℂ (fun z : ℂ => Complex.sqrt ((1+z)/(1-z))) z :=
    (Complex.differentiableOn_sqrt.analyticAt
      (Complex.isOpen_slitPlane.mem_nhds (slit_cayley_argument z hz))).comp
        (f := fun t : ℂ => (1+t)/(1-t)) harg
  have hp := sqrt_re_positive_on_slit _ (slit_cayley_argument z hz)
  apply (hs.sub analyticAt_const).div (hs.add analyticAt_const)
  intro he
  change Complex.sqrt ((1+z)/(1-z))+1 = 0 at he
  have hh := congrArg Complex.re he
  simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at hh
  linarith

/-- Biholomorphism onto the slit plane: both maps are analytic and the
explicit formulas are inverse. -/
theorem level_disk_biholomorphism :
    AnalyticOnNhd ℂ complexDiskLevel (Metric.ball 0 1) ∧
    AnalyticOnNhd ℂ levelDiskInverse Preprint.slitPlane ∧
    Set.BijOn complexDiskLevel (Metric.ball 0 1) Preprint.slitPlane := by
  refine ⟨?_,levelDiskInverse_analytic,?_,complexDiskLevel_injective,?_⟩
  · intro d hd
    exact (analyticAt_const.mul analyticAt_id).div
      (analyticAt_const.add (analyticAt_id.pow 2))
      (complexDiskLevel_denominator d (by simpa using hd))
  · intro d hd
    exact complexDiskLevel_slit d (by simpa using hd)
  · intro z hz
    exact ⟨levelDiskInverse z,by simpa using levelDiskInverse_mem z hz,levelDiskInverse_right z hz⟩

end HarperSquare.EdgeSteps
