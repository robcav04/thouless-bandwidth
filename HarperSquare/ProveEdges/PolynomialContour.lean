import HarperSquare.ProveEdges.PolynomialResidues
import HarperSquare.ProveEdges.EnergyDecay

noncomputable section
open scoped Topology
open Polynomial Filter MeasureTheory Set Complex
namespace HarperSquare.ProveEdges

lemma real_pole_integrable (z : ℂ) (hz : z.im ≠ 0) (a b : ℝ) :
    IntervalIntegrable (fun E : ℝ => ((E:ℂ)-z)⁻¹) volume a b := by
  apply Continuous.intervalIntegrable
  apply Continuous.inv₀ (by fun_prop)
  intro E he
  have hh := congrArg Complex.im he
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at hh
  exact hz hh

lemma eval_nonzero_of_avoiding_roots (p : ℂ[X]) (hp : p ≠ 0) (w : ℂ)
    (hw : ∀ a ∈ p.roots.toFinset, w ≠ a) : p.eval w ≠ 0 := by
  intro he
  exact hw w (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he)) rfl

/-- The finite upper-energy contour is the sum of its upper simple
residues, exactly as in Proposition 2.3, Step 1. -/
lemma upper_contour_polynomial (p : ℂ[X]) (hm : p.Monic) (hs : p.Splits)
    (hsep : p.Separable) (hn : 0 < p.natDegree)
    (hr : ∀ a ∈ p.roots.toFinset, a.im ≠ 0) (R : ℝ)
    (hR : ∀ a ∈ p.roots.toFinset, ‖a‖ < R) :
    (∫ E in (-R)..R, (p.eval (E:ℂ))⁻¹)+
      energyArc (fun w => (p.eval w)⁻¹) R 0 Real.pi =
      (2*Real.pi*Complex.I)*∑ a ∈ p.roots.toFinset.filter (fun a => 0 < a.im),
        (p.derivative.eval a)⁻¹ := by
  classical
  let s := p.roots.toFinset
  let c := fun a : ℂ => (p.derivative.eval a)⁻¹
  have hp (E : ℝ) : p.eval (E:ℂ) ≠ 0 := by
    apply eval_nonzero_of_avoiding_roots p hm.ne_zero
    intro a ha he
    exact hr a ha (by rw [← he]; simp)
  have hline : (∫ E in (-R)..R, (p.eval (E:ℂ))⁻¹) =
      ∑ a ∈ s, c a*(∫ E in (-R)..R, ((E:ℂ)-a)⁻¹) := by
    calc
      _ = ∫ E in (-R)..R, ∑ a ∈ s, c a*((E:ℂ)-a)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro E _
        exact simple_partial_fractions p hm hs hsep hn _ (hp E)
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum (fun a ha =>
          (real_pole_integrable a (hr a ha) (-R) R).const_mul (c a))]
        simp only [intervalIntegral.integral_const_mul]
        rfl
  have harc : energyArc (fun w => (p.eval w)⁻¹) R 0 Real.pi =
      ∑ a ∈ s, c a*energyArc (fun w => (w-a)⁻¹) R 0 Real.pi := by
    unfold energyArc
    calc
      _ = ∫ θ in (0:ℝ)..Real.pi, ∑ a ∈ s,
          c a*((circleMap 0 R θ*Complex.I)*(circleMap 0 R θ-a)⁻¹) := by
        apply intervalIntegral.integral_congr
        intro θ _
        dsimp only
        have hz : p.eval (circleMap 0 R θ) ≠ 0 := by
          apply eval_nonzero_of_avoiding_roots p hm.ne_zero
          intro a ha he
          have h := hR a ha
          rw [← he, norm_circleMap_zero] at h
          exact (le_abs_self R).not_gt h
        rw [simple_partial_fractions p hm hs hsep hn _ hz, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        dsimp [c]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum (fun a ha =>
          (energyArc_pole_integrable a R 0 Real.pi (hR a ha)).const_mul (c a))]
        simp only [intervalIntegral.integral_const_mul]
        rfl
  rw [hline, harc, ← Finset.sum_add_distrib]
  simp_rw [← mul_add]
  rw [show (∑ a ∈ s, c a*((∫ E in (-R)..R, ((E:ℂ)-a)⁻¹)+
        energyArc (fun w => (w-a)⁻¹) R 0 Real.pi)) =
      ∑ a ∈ s, c a*(if 0 < a.im then 2*Real.pi*Complex.I else 0) by
    apply Finset.sum_congr rfl
    intro a ha
    rw [upper_contour_simple_pole a (hr a ha) R (hR a ha)]]
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> ring

/-- Letting the large semicircle tend to infinity in the preceding
closed contour. The decay hypothesis is precisely q>1 in 2.3. -/
lemma upper_polynomial_residue_limit (p : ℂ[X]) (hm : p.Monic) (hs : p.Splits)
    (hsep : p.Separable) (hn : 2 ≤ p.natDegree)
    (hr : ∀ a ∈ p.roots.toFinset, a.im ≠ 0) :
    Tendsto (fun R : ℝ => ∫ E in (-R)..R, (p.eval (E:ℂ))⁻¹) atTop
      (𝓝 ((2*Real.pi*Complex.I)*∑ a ∈ p.roots.toFinset.filter (fun a => 0 < a.im),
        (p.derivative.eval a)⁻¹)) := by
  classical
  let B : ℝ := 1+∑ a ∈ p.roots.toFinset, ‖a‖
  have hlim := (energy_upper_arc_vanishes p hn).const_sub
    ((2*Real.pi*Complex.I)*∑ a ∈ p.roots.toFinset.filter (fun a => 0 < a.im),
      (p.derivative.eval a)⁻¹)
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop B] with R hR
  have hb (a : ℂ) (ha : a ∈ p.roots.toFinset) : ‖a‖ < R := by
    have hh := Finset.single_le_sum (fun a _ => norm_nonneg a) ha
    dsimp [B] at hR
    linarith
  exact (eq_sub_iff_add_eq.mpr (upper_contour_polynomial p hm hs hsep (by omega) hr R hb)).symm

lemma complexLevel_root_nonreal (f : Flux) (z : ℂ) (hz : z.im ≠ 0) (a : ℂ)
    (ha : a ∈ (complexLevel f z).roots.toFinset) : a.im ≠ 0 := by
  intro hi
  have he : ((a.re:ℝ):ℂ) = a := by
    apply Complex.ext <;> simp [hi]
  apply complexLevel_no_real_root f z hz a.re
  rw [he]
  exact (Polynomial.mem_roots (complexLevel_ne_zero f z)).mp (Multiset.mem_toFinset.mp ha)

lemma upper_energy_residue_limit (f : Flux) (hq : 1 < f.q) (z : ℂ) (hz : 0 < z.im) :
    Tendsto (fun R : ℝ => (f.q:ℂ)/(Real.pi*Complex.I)*
      ∫ E in (-R)..R, ((((P f).eval E:ℝ):ℂ)-4*z)⁻¹) atTop
      (𝓝 (2*f.q*∑ a ∈ (complexLevel f z).roots.toFinset.filter (fun a => 0 < a.im),
        ((complexLevel f z).derivative.eval a)⁻¹)) := by
  have hh := (upper_polynomial_residue_limit (complexLevel f z)
    (complexLevel_monic f z) (IsAlgClosed.splits _) (complexLevel_separable f z hz.ne')
    (by rw [complexLevel_degree]; omega) (complexLevel_root_nonreal f z hz.ne')).const_mul
      ((f.q:ℂ)/(Real.pi*Complex.I))
  have he (E : ℝ) : (complexLevel f z).eval (E:ℂ) = (((P f).eval E:ℝ):ℂ)-4*z := by
    simp only [complexLevel, eval_sub, eval_C]
    have hr : ((P f).map Complex.ofRealHom).eval (E:ℂ) = (((P f).eval E:ℝ):ℂ) :=
      Polynomial.eval_map_apply Complex.ofRealHom E
    rw [hr]
  simp_rw [he] at hh
  convert hh using 1
  congr 1
  field_simp
  <;> ring

lemma energy_inverse_integrable (f : Flux) (hq : 1 < f.q) (z : ℂ) (hz : 0 < z.im) :
    Integrable (fun E : ℝ => ((((P f).eval E:ℝ):ℂ)-4*z)⁻¹) := by
  have hh := polynomial_inverse_integrable (complexLevel f z)
    (by rw [complexLevel_degree]; omega) (complexLevel_no_real_root f z hz.ne')
  convert hh using 1
  funext E
  simp only [complexLevel, eval_sub, eval_C]
  have hr : ((P f).map Complex.ofRealHom).eval (E:ℂ) = (((P f).eval E:ℝ):ℂ) :=
    Polynomial.eval_map_apply Complex.ofRealHom E
  rw [hr]

end HarperSquare.ProveEdges
