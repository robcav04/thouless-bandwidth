import HarperSquare.ProveEdges.ImaginarySlope
import HarperSquare.ProveEdges.UpperResponse
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology ComplexConjugate
open Polynomial Filter Set
namespace HarperSquare.ProveEdges

lemma complexLevel_conjugate_eval (f : Flux) (z a : ℂ) :
    (complexLevel f (conj z)).eval (conj a) = conj ((complexLevel f z).eval a) := by
  simp only [complexLevel, eval_sub, eval_C, eval_mul, eval_ofNat, real_polynomial_conj_eval, map_sub, map_mul,
    map_ofNat]

lemma complexLevel_conjugate_roots (f : Flux) (z : ℂ) (hz : z.im ≠ 0) :
    (complexLevel f (conj z)).roots.toFinset =
      (complexLevel f z).roots.toFinset.image conj := by
  classical
  let I := {a : ℂ // a ∈ (complexLevel f z).roots.toFinset}
  have he := StopProofs.polynomial_roots_eq_image (complexLevel f (conj z))
    (complexLevel_ne_zero f (conj z)) (fun i : I => conj (i:ℂ))
    (by intro i j hij; apply Subtype.ext; exact (starRingEnd ℂ).injective hij)
    (by
      intro i
      rw [complexLevel_conjugate_eval]
      have hr : (complexLevel f z).eval (i:ℂ) = 0 :=
        (mem_roots (complexLevel_ne_zero f z)).mp (Multiset.mem_toFinset.mp i.property)
      rw [hr, map_zero]) (by
      rw [complexLevel_degree]
      have hc := simple_roots_card (complexLevel f z) (IsAlgClosed.splits _)
        (complexLevel_separable f z hz)
      rw [complexLevel_degree] at hc
      simpa only [I, Fintype.card_coe] using hc.symm)
  rw [he]
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.property, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, hb⟩, rfl⟩

lemma residueValue_conjugate (f : Flux) (a : ℂ) :
    residueValue f (conj a) = conj (residueValue f a) := by
  simp only [residueValue, real_polynomial_conj_eval, map_inv₀]

def lowerEnergyResponse (f : Flux) (z : ℂ) : ℂ := conj (upperEnergyResponse f (conj z))

/-- The lower-half-plane response is the Schwarz reflection of the
upper response, as specified in Proposition 2.3, Step 1. -/
lemma lowerEnergyResponse_sum (f : Flux) (z : ℂ) (hz : z.im < 0) :
    lowerEnergyResponse f z =
      2*f.q*∑ a ∈ (complexLevel f z).roots.toFinset.filter (fun a => a.im < 0), residueValue f a := by
  classical
  unfold lowerEnergyResponse upperEnergyResponse
  rw [complexLevel_conjugate_roots f z hz.ne, Finset.filter_image,
    Finset.sum_image (fun _ _ _ _ h => (starRingEnd ℂ).injective h)]
  simp only [map_mul, map_ofNat, Complex.conj_natCast, map_sum, residueValue_conjugate,
    Complex.conj_conj, Complex.conj_im, neg_pos]

lemma lowerEnergyResponse_analytic (f : Flux) (z : ℂ) (hz : z.im < 0) :
    AnalyticAt ℂ (lowerEnergyResponse f) z := by
  have hd : DifferentiableOn ℂ (lowerEnergyResponse f) {t : ℂ | t.im < 0} := by
    intro t ht
    change t.im < 0 at ht
    have hh := (upperEnergyResponse_analytic f (conj t) (by simpa using neg_pos.mpr ht)).differentiableAt.conj_conj
    convert! hh.differentiableWithinAt using 1 <;>
      simp only [Complex.conj_conj, Function.comp_def, lowerEnergyResponse]
  exact hd.analyticAt ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz)

end HarperSquare.ProveEdges

