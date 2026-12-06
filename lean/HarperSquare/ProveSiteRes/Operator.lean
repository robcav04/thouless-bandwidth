import HarperSquare.Interfaces
import HarperSquare.PreprintHilbert
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open scoped Topology InnerProductSpace
open Polynomial
namespace HarperSquare.ProveSiteRes

instance squareState_nontrivial : Nontrivial Preprint.SquareState := by
  refine ⟨⟨0, Preprint.originVector, ?_⟩⟩
  intro h
  have he := congrArg (fun v : Preprint.SquareState => v (0,0)) h
  simpa [Preprint.originVector, lp.single_apply] using he

/-- Appendix A.1, Step 1: the coordinate realization of the lattice operator
intertwines every power, hence every real polynomial, with formal amplitudes. -/
theorem hilbert_power_coordinates (f : Flux) (d : ℕ) (v : Preprint.SquareState) :
    (fun s => ((Preprint.hilbertH f)^d) v s) =
      ((squareHarper f)^d) (fun s => v s) := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, Module.End.mul_apply]
    rw [ih]
    congr 1
    funext s
    exact ((Preprint.hilbert_hops_spec f).1 v s.1 s.2).2.2

theorem hilbert_polynomial_coordinates (f : Flux) (p : ℝ[X])
    (v : Preprint.SquareState) :
    (fun s => (Polynomial.aeval (Preprint.hilbertH f) p) v s) =
      (Polynomial.aeval (squareHarper f) p) (fun s => v s) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [map_add, ContinuousLinearMap.add_apply, lp.coeFn_add,
      LinearMap.add_apply, hp, hr]
  | monomial d r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, Module.End.mul_apply, LinearMap.smul_apply,
      Module.End.one_apply]
    change (fun s => r • (((Preprint.hilbertH f)^d) v s)) = _
    rw [show (fun s => r • (((Preprint.hilbertH f)^d) v s)) =
      r • (fun s => (((Preprint.hilbertH f)^d) v s)) from rfl,
      hilbert_power_coordinates]

/-- §2, (2.3): the same whole-period moments in the Hilbert and amplitude models. -/
theorem whole_period_coordinates (f : Flux) (d : ℕ) (v : Preprint.SquareState) :
    (fun s => ((Polynomial.aeval (Preprint.hilbertH f) (P f))^d) v s) =
      ((Polynomial.aeval (squareHarper f) (P f))^d) (fun s => v s) := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, Module.End.mul_apply, ih,
      hilbert_polynomial_coordinates]

theorem origin_coefficient (v : Preprint.SquareState) :
    inner ℂ Preprint.originVector v = v (0,0) := by
  simp [Preprint.originVector, lp.inner_single_left]

theorem origin_coordinates :
    (fun s => Preprint.originVector s) =
      (fun s : ℤ × ℤ => if s = (0,0) then (1:ℂ) else 0) := by
  funext s
  simp [Preprint.originVector, lp.single_apply, Pi.single_apply, eq_comm]

/-- §2, (2.3): each of the four whole-period unitary hops has norm at most one. -/
theorem unitary_norm_le_one (A : Preprint.SquareOperator)
    (h : A.adjoint*A = 1) : ‖A‖ ≤ 1 := by
  have hn := ContinuousLinearMap.norm_adjoint_comp_self A
  change ‖A.adjoint*A‖ = ‖A‖*‖A‖ at hn
  rw [h, norm_one] at hn
  nlinarith [norm_nonneg A]

theorem four_hop_norm (U V : Preprint.SquareOperator) (n : ℕ)
    (hU : U.adjoint*U = 1) (hU' : U*U.adjoint = 1)
    (hV : V.adjoint*V = 1) (hV' : V*V.adjoint = 1) :
    ‖U^n+U.adjoint^n+V^n+V.adjoint^n‖ ≤ 4 := by
  have hpow (A : Preprint.SquareOperator) (h : A.adjoint*A = 1) : ‖A^n‖ ≤ 1 :=
    (norm_pow_le A n).trans (pow_le_one₀ (norm_nonneg _) (unitary_norm_le_one A h))
  have h₁ := norm_add_le (U^n) (U.adjoint^n)
  have h₂ := norm_add_le (U^n+U.adjoint^n) (V^n)
  have h₃ := norm_add_le (U^n+U.adjoint^n+V^n) (V.adjoint^n)
  have hu := hpow U hU
  have hv := hpow V hV
  have hua := hpow U.adjoint (by simpa only [ContinuousLinearMap.adjoint_adjoint] using hU')
  have hva := hpow V.adjoint (by simpa only [ContinuousLinearMap.adjoint_adjoint] using hV')
  linarith

theorem whole_period_norm (f : Flux) :
    ‖Polynomial.aeval (Preprint.hilbertH f) (P f)‖ ≤ 4 := by
  obtain ⟨_, _, hU, hU', hV, hV'⟩ := Preprint.hilbert_hops_spec f
  rw [(Preprint.hilbert_chambers f).1]
  exact four_hop_norm _ _ f.q hU hU' hV hV'

theorem hilbertH_selfAdjoint (f : Flux) : IsSelfAdjoint (Preprint.hilbertH f) := by
  change star (Preprint.hilbertH f) = Preprint.hilbertH f
  simp only [Preprint.hilbertH,ContinuousLinearMap.star_eq_adjoint,
    map_add,ContinuousLinearMap.adjoint_adjoint]
  abel

theorem hilbertH_norm (f : Flux) : ‖Preprint.hilbertH f‖ ≤ 4 := by
  obtain ⟨_,_,hU,hU',hV,hV'⟩ := Preprint.hilbert_hops_spec f
  simpa only [Preprint.hilbertH,pow_one] using
    four_hop_norm (Preprint.hilbertU f) (Preprint.hilbertV f) 1 hU hU' hV hV'

/-- §2, (2.3), and B.3: the convergent bounded-operator geometric series. -/
theorem operator_neumann (f : Flux) (t : ℝ) (ht : |t| < 4) :
    HasSum (fun d : ℕ => (t/16:ℂ)^d * inner ℂ Preprint.originVector
      (((Polynomial.aeval (Preprint.hilbertH f) (P f))^d) Preprint.originVector))
      (inner ℂ Preprint.originVector
        ((Ring.inverse ((1 : Preprint.SquareOperator) -
          (t/16:ℂ) • Polynomial.aeval (Preprint.hilbertH f) (P f)))
          Preprint.originVector)) := by
  have hnorm : ‖(t/16:ℂ) • Polynomial.aeval (Preprint.hilbertH f) (P f)‖ < 1 := by
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    norm_num only [Complex.norm_ofNat]
    have h := mul_le_mul_of_nonneg_left (whole_period_norm f) (by positivity : 0 ≤ |t|/16)
    nlinarith
  have hs := hasSum_geom_series_inverse
    ((t/16:ℂ) • Polynomial.aeval (Preprint.hilbertH f) (P f)) hnorm
  have he := hs.mapL (ContinuousLinearMap.apply ℂ Preprint.SquareState Preprint.originVector)
  have hi := he.mapL (innerSL ℂ Preprint.originVector)
  simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, _root_.smul_pow, ContinuousLinearMap.smul_apply, inner_smul_right,
    smul_eq_mul] using hi

end HarperSquare.ProveSiteRes
