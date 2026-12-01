import HarperSquare.ProveEdges.UpperResponse
import HarperSquare.ProveEdges.ImaginarySlope

noncomputable section
open Polynomial Finset
namespace HarperSquare.ProveEdges

lemma complexLevel_real_map (f : Flux) (x : ℝ) :
    complexLevel f (x:ℂ) = (P f-C (4*x)).map Complex.ofRealHom := by
  simp [complexLevel, Polynomial.map_sub, Polynomial.map_C]

lemma complexLevel_real_roots (f : Flux) (x : ℝ) (hx : x ∈ band) :
    (complexLevel f (x:ℂ)).roots.toFinset = (levelRoots f x).image Complex.ofReal := by
  classical
  rw [complexLevel_real_map, (level_splits_of_chambers f (prop1_chambers f) x hx).roots_map]
  ext a
  simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_image, levelRoots]
  rfl

lemma residueValue_real (f : Flux) (E : ℝ) :
    residueValue f (E:ℂ) = (((P f).derivative.eval E)⁻¹:ℝ) := by
  have hr : ((P f).derivative.map Complex.ofRealHom).eval (E:ℂ) =
      (((P f).derivative.eval E:ℝ):ℂ) := Polynomial.eval_map_apply Complex.ofRealHom E
  rw [residueValue, hr, Complex.ofReal_inv]

lemma complexLevel_band_separable (f : Flux) (x : ℝ) (hx : x ∈ band) :
    (complexLevel f (x:ℂ)).Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ _ _).mpr
  intro a
  by_cases ha : (complexLevel f (x:ℂ)).eval a = 0
  · right
    have hm := Multiset.mem_toFinset.mpr ((mem_roots (complexLevel_ne_zero f x)).mpr ha)
    rw [complexLevel_real_roots f x hx] at hm
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hm
    have hd := ((prop1_simple_roots f x hx).2 E hE).2
    have hr : ((P f).derivative.map Complex.ofRealHom).eval (E:ℂ) =
        (((P f).derivative.eval E:ℝ):ℂ) := Polynomial.eval_map_apply Complex.ofRealHom E
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, complexLevel,
      derivative_sub, derivative_C, sub_zero, derivative_map, hr, Complex.ofReal_ne_zero] using hd
  · left
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using ha

lemma real_residue_sum_zero (f : Flux) (hq : 1 < f.q) (x : ℝ) (hx : x ∈ band) :
    ∑ E ∈ levelRoots f x, ((P f).derivative.eval E)⁻¹ = 0 := by
  classical
  have hh := simple_residues_sum_zero (complexLevel f x) (complexLevel_monic f x)
    (IsAlgClosed.splits _) (complexLevel_band_separable f x hx) (by rw [complexLevel_degree]; exact hq)
  have he : ∑ a ∈ (complexLevel f (x:ℂ)).roots.toFinset, residueValue f a = 0 := by
    simpa only [residueValue, complexLevel, derivative_sub, derivative_C, sub_zero,
      derivative_map] using hh
  rw [complexLevel_real_roots f x hx, Finset.sum_image (fun _ _ _ _ h => Complex.ofReal_injective h)] at he
  simp_rw [residueValue_real] at he
  exact_mod_cast he

lemma abs_inverse_sum_of_zero_sum {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (hz : ∑ i ∈ s, (d i)⁻¹ = 0) :
    ∑ i ∈ s, |d i|⁻¹ = 2*∑ i ∈ s.filter (fun i => 0 < d i), (d i)⁻¹ := by
  classical
  have hh (i : ι) : |d i|⁻¹ = 2*(if 0 < d i then (d i)⁻¹ else 0)-(d i)⁻¹ := by
    by_cases hi : 0 < d i
    · rw [if_pos hi, abs_of_pos hi]; ring
    · rw [if_neg hi, abs_of_nonpos (le_of_not_gt hi), inv_neg]; ring
  simp_rw [hh]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz, sub_zero, Finset.sum_filter]

/-- The zero total residue changes twice the positive-slope residue
sum into the density, as displayed in Proposition 2.3, Step 1. -/
lemma density_positive_residue_sum (f : Flux) (hq : 1 < f.q) (x : ℝ) (hx : x ∈ band) :
    (g f x:ℂ) = 2*f.q*∑ E ∈ (levelRoots f x).filter
      (fun E => 0 < (P f).derivative.eval E), residueValue f E := by
  have hh := abs_inverse_sum_of_zero_sum (levelRoots f x)
    (fun E => (P f).derivative.eval E) (real_residue_sum_zero f hq x hx)
  have he : g f x = 2*f.q*∑ E ∈ (levelRoots f x).filter
      (fun E => 0 < (P f).derivative.eval E), ((P f).derivative.eval E)⁻¹ := by
    unfold g rootWeight
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum, hh]
    ring
  rw [he]
  push_cast
  simp_rw [residueValue_real]
  simp only [Complex.ofReal_inv]

lemma density_positive_complex_residues (f : Flux) (hq : 1 < f.q) (x : ℝ) (hx : x ∈ band) :
    (g f x:ℂ) = 2*f.q*∑ a ∈ (complexLevel f x).roots.toFinset.filter
      (fun a => 0 < polynomialImSlope (P f) a), residueValue f a := by
  classical
  rw [complexLevel_real_roots f x hx, Finset.filter_image,
    Finset.sum_image (fun _ _ _ _ h => Complex.ofReal_injective h)]
  simp only [polynomialImSlope_real]
  exact density_positive_residue_sum f hq x hx

end HarperSquare.ProveEdges
