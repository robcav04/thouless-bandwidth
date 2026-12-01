import HarperSquare.ProveEdges.BandRoot
import HarperSquare.ProveEdges.BandMotion
import HarperSquare.ProveEdges.PolynomialResidues
import HarperSquare.ProveEdges.PeriodOne

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Polynomial Filter Set
namespace HarperSquare.ProveEdges

lemma firstBlock_level_polynomial (f : Flux) (hq : 1 < f.q) (γ : ℝ) :
    (firstBlock f γ).charpoly = complexLevel f (Real.cos γ) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro w ⟨E, rfl⟩
  change (firstBlock f γ).charpoly.eval (E:ℂ) = (complexLevel f (Real.cos γ)).eval (E:ℂ)
  rw [firstBlock_charpoly f hq γ, tiedBlock_level]
  have he : ((P f).map Complex.ofRealHom).eval (E:ℂ) = (((P f).eval E:ℝ):ℂ) :=
    Polynomial.eval_map_apply Complex.ofRealHom E
  simp only [complexLevel, eval_sub, eval_C, he]

/-- Chambers' Hermitian tied blocks exclude every upper energy
preimage of the CLOSED band, including its endpoints: 9.2, Step 1. -/
lemma closed_level_root_real (f : Flux) (x : ℝ) (hx : x ∈ closedBand) (a : ℂ)
    (ha : (complexLevel f x).eval a = 0) : a.im = 0 := by
  classical
  by_cases hq : f.q = 1
  · have hroot : a = 4*(x:ℂ) := by
      simpa only [complexLevel, period_one_polynomial f hq, Polynomial.map_X,
        eval_sub, eval_X, eval_C, sub_eq_zero] using ha
    rw [hroot]
    simp
  · have hq' : 1 < f.q := by have := f.q_pos; omega
    have hc : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
    rw [← hc, ← firstBlock_level_polynomial f hq', orderedEnergy_charpoly, eval_prod] at ha
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp ha
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
    rw [hi]
    simp

def energyLevel (f : Flux) (w : ℂ) : ℂ := ((P f).map Complex.ofRealHom).eval w/4

lemma upper_energyLevel_exterior (f : Flux) (w : ℂ) (hw : 0 < w.im) :
    energyLevel f w ∈ exteriorComplex := by
  by_cases hi : (energyLevel f w).im = 0
  · right
    by_contra hn
    have hr : (energyLevel f w).re ∈ closedBand := abs_le.mp (le_of_not_gt hn)
    have he : ((energyLevel f w).re:ℂ) = energyLevel f w := by
      apply Complex.ext <;> simp [hi]
    have hz : (complexLevel f (energyLevel f w).re).eval w = 0 := by
      rw [he]
      simp only [complexLevel, eval_sub, eval_C, energyLevel]
      ring
    exact hw.ne' (closed_level_root_real f _ hr w hz)
  · exact Or.inl hi

lemma energyLevel_analytic (f : Flux) (w : ℂ) : AnalyticAt ℂ (energyLevel f) w := by
  exact (((P f).map Complex.ofRealHom).differentiable.div_const 4).analyticAt w

def exteriorEnergyIntegrand (f : Flux) (x : ℝ) (w : ℂ) : ℂ :=
  ((energyLevel f w-(x:ℂ))*bandRoot (energyLevel f w))⁻¹

lemma exteriorEnergyIntegrand_analytic (f : Flux) (x : ℝ) (hx : x ∈ band)
    (w : ℂ) (hw : 0 < w.im) : AnalyticAt ℂ (exteriorEnergyIntegrand f x) w := by
  have hext := upper_energyLevel_exterior f w hw
  have hne : energyLevel f w-(x:ℂ) ≠ 0 := by
    intro he
    have hz := sub_eq_zero.mp he
    rw [hz] at hext
    have hh := abs_lt.mpr hx
    have hout : 1 < |x| := by
      simpa only [exteriorComplex, mem_setOf_eq, Complex.ofReal_im, ne_self_iff_false,
        false_or, Complex.ofReal_re] using hext
    exact (not_lt_of_ge hh.le) hout
  exact ((energyLevel_analytic f w).sub analyticAt_const |>.mul
    ((bandRoot_analytic _ hext).comp (energyLevel_analytic f w))).inv
      (mul_ne_zero hne (bandRoot_ne_zero _ hext))

end HarperSquare.ProveEdges
