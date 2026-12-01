import HarperSquare.ProveEdges.EnergyBoundary

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Polynomial Complex
namespace HarperSquare.ProveEdges

/-- Exact polynomial Taylor factorization behind the quadratic
expansion at a touch in Proposition 9.2, Step 2e. -/
lemma polynomial_quadratic_factor (p : ℝ[X]) (E : ℝ) :
    ∃ h : ℝ[X], p = C (p.eval E)+C (p.derivative.eval E)*(X-C E)+(X-C E)^2*h ∧
      h.eval E = p.derivative.derivative.eval E/2 := by
  have hdiv : X-C E ∣ p-C (p.eval E) := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot]
  obtain ⟨h₁, h₁eq⟩ := hdiv
  have h₁val : h₁.eval E = p.derivative.eval E := by
    have hh := congrArg (fun q : ℝ[X] => q.derivative.eval E) h₁eq
    simpa [derivative_sub, derivative_mul] using hh.symm
  have hdiv₂ : X-C E ∣ h₁-C (p.derivative.eval E) := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot, h₁val]
  obtain ⟨h₂, h₂eq⟩ := hdiv₂
  have heq : p = C (p.eval E)+C (p.derivative.eval E)*(X-C E)+(X-C E)^2*h₂ := by
    linear_combination h₁eq+(X-C E)*h₂eq
  refine ⟨h₂, heq, ?_⟩
  have hh := congrArg (fun q : ℝ[X] => q.derivative.derivative.eval E) heq
  simp [derivative_add, derivative_mul, derivative_pow] at hh
  linarith

lemma energy_quadratic_factor (f : Flux) (E : ℝ)
    (hd : (P f).derivative.eval E = 0) :
    ∃ h : ℝ[X], (∀ w : ℂ, energyLevel f w = (((P f).eval E/4:ℝ):ℂ)+
      (w-(E:ℂ))^2*((h.map Complex.ofRealHom).eval w/4)) ∧
      h.eval E/4 = (P f).derivative.derivative.eval E/8 := by
  obtain ⟨h, heq, hv⟩ := polynomial_quadratic_factor (P f) E
  refine ⟨h, ?_, by rw [hv]; ring⟩
  intro w
  simp only [hd, C_0, zero_mul, add_zero] at heq
  rw [energyLevel, heq]
  simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    eval_add, eval_C, eval_mul, eval_pow, eval_sub, eval_X,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofRealHom_eq_coe]
  ring

end HarperSquare.ProveEdges
