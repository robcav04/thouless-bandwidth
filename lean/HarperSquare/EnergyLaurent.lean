import HarperSquare.EnergyChambers
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.Basic

noncomputable section
open scoped LaurentPolynomial
open Matrix Polynomial
namespace HarperSquare

def energyPhaseUnit (a : ℝ) : ℂˣ := Units.mk0 (phase a) (Complex.exp_ne_zero _)

theorem phase_range_infinite : (Set.range phase).Infinite := by
  intro h
  have hf : (Set.range (fun a => (phase a).re)).Finite := by
    apply (h.image Complex.re).subset
    rintro z ⟨a,rfl⟩
    exact ⟨phase a,⟨a,rfl⟩,rfl⟩
  have heq : (fun a => (phase a).re)=Real.cos := by
    funext a
    rw [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  rw [heq] at hf
  exact Real.range_cos_infinite hf

/-- Unit phases separate Laurent polynomials; clearing a negative power reduces this
to the finite-root theorem for ordinary polynomials. The coefficient ring may itself
be separated by a family of complex characters. -/
theorem laurent_zero_of_phase_eval {R : Type*} [CommRing R] {ι : Type*}
    (χ : ι → R →+* ℂ) (hsep : ∀ r : R, (∀ i, χ i r=0) → r=0)
    (l : LaurentPolynomial R)
    (hl : ∀ i b, LaurentPolynomial.eval₂ (χ i) (energyPhaseUnit b) l=0) : l=0 := by
  obtain ⟨n,p,hp⟩ := LaurentPolynomial.exists_T_pow l
  have hm (i : ι) : p.map (χ i)=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply phase_range_infinite.mono
    rintro z ⟨b,rfl⟩
    change (p.map (χ i)).eval (phase b)=0
    have he := congrArg (LaurentPolynomial.eval₂ (χ i) (energyPhaseUnit b)) hp
    rw [map_mul,hl i b,zero_mul,LaurentPolynomial.eval₂_toLaurent] at he
    change Polynomial.eval₂ (χ i) (phase b) p=0 at he
    simpa only [Polynomial.eval_map] using he
  have hpzero : p=0 := by
    ext k
    apply hsep
    intro i
    have hc := congrArg (fun p : ℂ[X] => p.coeff k) (hm i)
    simpa using hc
  have hz : l*LaurentPolynomial.T (n:ℤ)=0 := by
    rw [← hp,hpzero,map_zero]
  have hc := congrArg (fun r => r*LaurentPolynomial.T (-(n:ℤ))) hz
  simpa only [LaurentPolynomial.mul_T_assoc, add_neg_cancel,
    LaurentPolynomial.T_zero, mul_one, zero_mul] using hc

abbrev EnergyLaurent := LaurentPolynomial (LaurentPolynomial ℂ)

def energyPhaseEval (a b : ℝ) : EnergyLaurent →+* ℂ :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) (energyPhaseUnit a))
    (energyPhaseUnit b)

theorem energyLaurent_zero (l : EnergyLaurent)
    (h : ∀ a b, energyPhaseEval a b l=0) : l=0 := by
  apply laurent_zero_of_phase_eval (fun a =>
    LaurentPolynomial.eval₂ (RingHom.id ℂ) (energyPhaseUnit a)) ?_ l h
  intro r hr
  apply laurent_zero_of_phase_eval (fun _ : Unit => RingHom.id ℂ)
    (fun z hz => hz ()) r
  intro i b
  exact hr b

theorem energyLaurent_ext (l m : EnergyLaurent)
    (h : ∀ a b, energyPhaseEval a b l=energyPhaseEval a b m) : l=m := by
  apply sub_eq_zero.mp
  apply energyLaurent_zero
  intro a b
  simp [h]

theorem energy_chambers_polynomial (f : Flux) (a b : ℝ) :
    (Hblock f a b).charpoly = (P f).map Complex.ofRealHom -
      Polynomial.C (phase a+(phase a)⁻¹+phase ((f.q:ℝ)*b)+(phase ((f.q:ℝ)*b))⁻¹) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro z ⟨E,rfl⟩
  change (Hblock f a b).charpoly.eval (E:ℂ) = _
  rw [energy_chambers,Polynomial.eval_sub,Polynomial.eval_C]
  have he : ((P f).map Complex.ofRealHom).eval (E:ℂ) = (((P f).eval E:ℝ):ℂ) := by
    simpa only [Complex.ofRealHom_eq_coe] using
      (Polynomial.eval_map_apply (p := P f) Complex.ofRealHom E)
  rw [he]
  ring

end HarperSquare
