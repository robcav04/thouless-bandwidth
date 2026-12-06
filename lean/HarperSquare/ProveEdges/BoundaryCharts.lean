import HarperSquare.ProveEdges.RealBoundaryResidues
import HarperSquare.ProveEdges.ConjugateRoots

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Polynomial Filter Set
namespace HarperSquare.ProveEdges

lemma band_complex_root_real (f : Flux) (x : ℝ) (hx : x ∈ band) (a : ℂ)
    (ha : a ∈ (complexLevel f x).roots.toFinset) :
    a.im = 0 ∧ a.re ∈ levelRoots f x := by
  rw [complexLevel_real_roots f x hx] at ha
  obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp ha
  simpa using And.intro (Complex.ofReal_im E) hE

lemma root_chart_filtered_sum {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℂ[X]) (e : I → ℂ) (hi : Function.Injective e)
    (hs : p.roots.toFinset = Finset.univ.image e) (b : ℂ → Prop) [DecidablePred b]
    (J : Finset I) (hJ : ∀ i, i ∈ J ↔ b (e i)) (c : ℂ → ℂ) :
    ∑ a ∈ p.roots.toFinset.filter b, c a = ∑ i ∈ J, c (e i) := by
  rw [hs, Finset.filter_image, Finset.sum_image (fun i _ j _ h => hi h)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hJ]

/-- Local finite-root continuation across each interior real level.
The positive derivative selects precisely the upper-moving roots; the
negative half is its Schwarz reflection. This is 2.3, Step 1. -/
lemma response_boundary_chart (f : Flux) (hq : 1 < f.q) (x : ℝ) (hx : x ∈ band) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (x:ℂ) ∧
      ∀ᶠ t in 𝓝 (x:ℂ),
        (0 < t.im → H t = upperEnergyResponse f t) ∧
        (t.im < 0 → H t = lowerEnergyResponse f t) ∧
        (t.im = 0 → H t = (g f t.re:ℂ)) := by
  classical
  let I := {a : ℂ // a ∈ (complexLevel f x).roots.toFinset}
  obtain ⟨e, he, hroots⟩ := all_energy_root_charts f x (complexLevel_band_separable f x hx)
  let d : I → ℝ := fun i => (P f).derivative.eval (i:ℂ).re
  have hiReal (i : I) : (i:ℂ).im = 0 ∧ (i:ℂ).re ∈ levelRoots f x :=
    band_complex_root_real f x hx i i.property
  have hiCast (i : I) : (((i:ℂ).re:ℝ):ℂ) = (i:ℂ) := by
    apply Complex.ext <;> simp [(hiReal i).1]
  have hd (i : I) : d i ≠ 0 := ((prop1_simple_roots f x hx).2 _ (hiReal i).2).2
  have hB : ∀ᶠ t in 𝓝 (x:ℂ), ∀ i : I,
      (0 < polynomialImSlope (P f) (e i t) ↔ 0 < d i) ∧
      polynomialImSlope (P f) (e i t) ≠ 0 := by
    apply eventually_all.mpr
    intro i
    have hc := (polynomialImSlope_continuous (P f)).continuousAt.comp (he i).1.continuousAt
    have hb0 : polynomialImSlope (P f) (e i x) = d i := by
      rw [(he i).2, ← hiCast i, polynomialImSlope_real]
    have hc' : Tendsto (fun t => polynomialImSlope (P f) (e i t)) (𝓝 (x:ℂ)) (𝓝 (d i)) := by
      simpa only [Function.comp_def, hb0] using hc.tendsto
    rcases (hd i).lt_or_gt with hn | hp
    · filter_upwards [hc'.eventually (isOpen_Iio.mem_nhds hn)] with t ht
      exact ⟨iff_of_false (not_lt.mpr ht.le) (not_lt.mpr hn.le), ht.ne⟩
    · filter_upwards [hc'.eventually (isOpen_Ioi.mem_nhds hp)] with t ht
      exact ⟨iff_of_true ht hp, ht.ne'⟩
  let J : Finset I := Finset.univ.filter (fun i => 0 < d i)
  let H : ℂ → ℂ := fun t => 2*f.q*∑ i ∈ J, residueValue f (e i t)
  have hH : AnalyticAt ℂ H (x:ℂ) := by
    apply analyticAt_const.mul
    apply Finset.analyticAt_fun_sum
    intro i _
    apply ((polynomial_eval_analyticAt ((P f).derivative.map Complex.ofRealHom)
      (e i x)).comp (he i).1).inv
    change ((P f).derivative.map Complex.ofRealHom).eval (e i x) ≠ 0
    rw [(he i).2, ← hiCast i]
    have hh : ((P f).derivative.map Complex.ofRealHom).eval ((i:ℂ).re:ℂ) =
        (((P f).derivative.eval (i:ℂ).re:ℝ):ℂ) := Polynomial.eval_map_apply Complex.ofRealHom _
    rw [hh]
    exact Complex.ofReal_ne_zero.mpr (hd i)
  refine ⟨H, hH, ?_⟩
  have hband : ∀ᶠ t : ℂ in 𝓝 (x:ℂ), t.re ∈ band :=
    Complex.continuous_re.continuousAt.eventually (isOpen_Ioo.mem_nhds hx)
  filter_upwards [hroots, hB, hband] with t ht hBt htb
  have hlevel (i : I) : (complexLevel f t).eval (e i t) = 0 := by
    apply (mem_roots (complexLevel_ne_zero f t)).mp
    apply Multiset.mem_toFinset.mp
    rw [ht.2]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have him (i : I) : 4*t.im = (e i t).im*polynomialImSlope (P f) (e i t) := by
    have hh := congrArg Complex.im (sub_eq_zero.mp (show
        ((P f).map Complex.ofRealHom).eval (e i t)-4*t = 0 by
      simpa only [complexLevel, eval_sub, eval_C] using hlevel i))
    rw [polynomial_im_eq_slope] at hh
    simpa using hh.symm
  have hpos (hup : 0 < t.im) (i : I) : 0 < (e i t).im ↔ 0 < d i := by
    rw [← (hBt i).1]
    have hh := him i
    have hn := (hBt i).2
    constructor
    · intro hi
      by_contra hnpos
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hi.le (le_of_not_gt hnpos)]
    · intro hb
      by_contra hnpos
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnpos) hb.le]
  have hneg (hdown : t.im < 0) (i : I) : (e i t).im < 0 ↔ 0 < d i := by
    rw [← (hBt i).1]
    have hh := him i
    constructor
    · intro hi
      by_contra hnpos
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hi.le (le_of_not_gt hnpos)]
    · intro hb
      by_contra hnpos
      nlinarith [mul_nonneg (le_of_not_gt hnpos) hb.le]
  constructor
  · intro hup
    unfold H upperEnergyResponse
    congr 1
    exact (root_chart_filtered_sum _ _ ht.1 ht.2 _ J
      (fun i => by simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]; exact (hpos hup i).symm)
      (residueValue f)).symm
  constructor
  · intro hdown
    rw [lowerEnergyResponse_sum f t hdown]
    unfold H
    congr 1
    exact (root_chart_filtered_sum _ _ ht.1 ht.2 _ J
      (fun i => by simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]; exact (hneg hdown i).symm)
      (residueValue f)).symm
  · intro hreal
    have hcast : (t.re:ℂ) = t := by apply Complex.ext <;> simp [hreal]
    have hh := density_positive_complex_residues f hq t.re htb
    rw [hcast] at hh
    rw [hh]
    unfold H
    congr 1
    exact (root_chart_filtered_sum _ _ ht.1 ht.2 _ J
      (fun i => by simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]; exact (hBt i).1.symm)
      (residueValue f)).symm

end HarperSquare.ProveEdges
