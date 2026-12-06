import HarperSquare.ProveEdges.BoundaryCharts
import HarperSquare.ProveEdges.CauchyPositivity

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ComplexConjugate
open Filter Set
namespace HarperSquare.ProveEdges

def energySlit : Set ℂ := {z | z.im ≠ 0 ∨ |z.re| < 1}

def continuedEnergyResponse (f : Flux) (z : ℂ) : ℂ :=
  if z.im = 0 then (g f z.re:ℂ) else
    if 0 < z.im then upperEnergyResponse f z else lowerEnergyResponse f z

lemma continuedEnergyResponse_upper (f : Flux) (z : ℂ) (hz : 0 < z.im) :
    continuedEnergyResponse f z = upperEnergyResponse f z := by
  simp only [continuedEnergyResponse, if_neg hz.ne', if_pos hz]

lemma continuedEnergyResponse_real (f : Flux) (x : ℝ) :
    continuedEnergyResponse f x = (g f x:ℂ) := by simp [continuedEnergyResponse]

lemma continuedEnergyResponse_analytic (f : Flux) (hq : 1 < f.q) :
    AnalyticOnNhd ℂ (continuedEnergyResponse f) energySlit := by
  intro z hz
  by_cases hi : z.im = 0
  · have hx : z.re ∈ band := abs_lt.mp (hz.resolve_left (not_not.mpr hi))
    have he : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hi]
    obtain ⟨H, hH, hchart⟩ := response_boundary_chart f hq z.re hx
    rw [he] at hH hchart
    apply hH.congr
    filter_upwards [hchart] with t ht
    unfold continuedEnergyResponse
    split_ifs with hr hup
    · exact ht.2.2 hr
    · exact ht.1 hup
    · exact ht.2.1 (lt_of_le_of_ne (le_of_not_gt hup) hr)
  · rcases lt_or_gt_of_ne hi with hn | hp
    · apply (lowerEnergyResponse_analytic f z hn).congr
      filter_upwards [Complex.continuous_im.continuousAt.eventually_lt_const hn] with t ht
      simp only [continuedEnergyResponse, if_neg ht.ne, if_neg (not_lt.mpr ht.le)]
    · apply (upperEnergyResponse_analytic f z hp).congr
      filter_upwards [Complex.continuous_im.continuousAt.eventually_const_lt hp] with t ht
      exact (continuedEnergyResponse_upper f t ht).symm

lemma density_positive_band (f : Flux) (x : ℝ) (hx : x ∈ band) : 0 < g f x := by
  classical
  have hq : 0 < (f.q:ℝ) := by exact_mod_cast f.q_pos
  have hnonempty : (levelRoots f x).Nonempty := Finset.card_pos.mp
    ((prop1_simple_roots f x hx).1.symm ▸ f.q_pos)
  apply Finset.sum_pos _ hnonempty
  intro E hE
  exact div_pos hq (abs_pos.mpr ((prop1_simple_roots f x hx).2 E hE).2)

lemma continuedEnergyResponse_positive (f : Flux) (hq : 1 < f.q) :
    ∀ z ∈ energySlit, 0 < (continuedEnergyResponse f z).re := by
  intro z hz
  by_cases hi : z.im = 0
  · have hx : z.re ∈ band := abs_lt.mp (hz.resolve_left (not_not.mpr hi))
    simpa only [continuedEnergyResponse, if_pos hi, Complex.ofReal_re] using density_positive_band f z.re hx
  · rcases lt_or_gt_of_ne hi with hn | hp
    · simp only [continuedEnergyResponse, if_neg hi, if_neg (not_lt.mpr hn.le),
        lowerEnergyResponse, Complex.conj_re]
      exact upperEnergyResponse_positive f hq (conj z) (by simpa using neg_pos.mpr hn)
    · rw [continuedEnergyResponse_upper f z hp]
      exact upperEnergyResponse_positive f hq z hp

end HarperSquare.ProveEdges
