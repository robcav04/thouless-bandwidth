import HarperSquare.BlockSteps.ComplexWrap
import HarperSquare.Interfaces
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
open scoped Topology ENNReal
open Matrix Polynomial MeasureTheory Filter Set
namespace HarperSquare.ProveSiteRes

/-- Appendix A.2, Step 1: the two roots of the characteristic polynomial
are exactly the two transfer multipliers, with their multiplicities harmless
for the spectral radius. -/
theorem radius_of_two_roots (A : Mat₂ ℂ) (u v : ℂ)
    (htrace : A.trace = u+v) (hdet : A.det = u*v) :
    (spectralRadius ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A)).toReal =
      max ‖u‖ ‖v‖ := by
  have hs : spectrum ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A) = {u,v} := by
    rw [AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) A]
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two]
    simp only [Polynomial.IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_mul,
      eval_C, htrace, hdet]
    rw [show z^2-(u+v)*z+u*v = (z-u)*(z-v) by ring, mul_eq_zero]
    simp only [sub_eq_zero, mem_insert_iff, mem_singleton_iff]
  rw [spectralRadius_eq_of_unital, hs]
  have he : (⨆ k ∈ ({u,v} : Set ℂ), (‖k‖₊:ℝ≥0∞)) =
      max (‖u‖₊:ℝ≥0∞) (‖v‖₊:ℝ≥0∞) := by
    apply le_antisymm
    · refine iSup₂_le fun k hk => ?_
      rcases hk with rfl | hk
      · exact le_max_left _ _
      · rw [mem_singleton_iff] at hk
        subst k
        exact le_max_right _ _
    · exact max_le (le_iSup₂_of_le u (by simp) le_rfl)
        (le_iSup₂_of_le v (by simp) le_rfl)
  rw [he, ENNReal.toReal_max (by simp) (by simp)]
  rfl

def growth (b : ℝ) : ℝ :=
  if 2 < |b| then Real.log (|b|/2+Real.sqrt ((b/2)^2-1)) else 0

/-- Appendix A.2, Step 1: for a real unimodular transfer matrix, the
unit-circle regime contributes zero and the growing root contributes arcosh. -/
theorem real_unimodular_growth (A : Mat₂ ℂ) (b : ℝ)
    (htrace : A.trace = (b:ℂ)) (hdet : A.det = 1) :
    Real.log (spectralRadius ℂ
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A)).toReal = growth b := by
  by_cases hb : 2 < |b|
  · let c := |b|/2
    let d := Real.sqrt (c^2-1)
    let σ : ℝ := if 0 < b then 1 else -1
    have hc : 1 < c := by dsimp [c]; linarith
    have hd : 0 ≤ d := Real.sqrt_nonneg _
    have hd2 : d^2 = c^2-1 := Real.sq_sqrt (by nlinarith)
    have hdc : d < c := by nlinarith
    have hσ2 : σ^2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hσabs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hσb : σ*|b| = b := by
      dsimp [σ]
      split_ifs with hp
      · rw [abs_of_pos hp, one_mul]
      · rw [abs_of_nonpos (le_of_not_gt hp)]; ring
    let u : ℂ := (σ*(c+d):ℝ)
    let v : ℂ := (σ*(c-d):ℝ)
    have huv : A.trace = u+v := by
      rw [htrace]
      dsimp [u,v]
      push_cast
      exact_mod_cast (show b = σ*(c+d)+σ*(c-d) by dsimp [c]; nlinarith)
    have hprod : A.det = u*v := by
      rw [hdet]
      dsimp [u,v]
      norm_cast
      calc
        1 = σ^2*(c^2-d^2) := by rw [hσ2, hd2]; ring
        _ = (σ*(c+d))*(σ*(c-d)) := by ring
    have hu : ‖u‖ = c+d := by
      dsimp [u]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hσabs,
        abs_of_pos (by linarith : 0 < c+d), one_mul]
    have hv : ‖v‖ = c-d := by
      dsimp [v]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hσabs,
        abs_of_pos (by linarith : 0 < c-d), one_mul]
    rw [radius_of_two_roots A u v huv hprod, hu, hv, max_eq_left (by linarith)]
    unfold growth
    rw [ite_eq_left hb]
    dsimp [c,d]
    rw [show (|b|/2)^2 = (b/2)^2 by rw [div_pow, sq_abs, div_pow]]
  · have hb2 : (b/2)^2 ≤ 1 := by
      have h := le_of_not_gt hb
      nlinarith [sq_abs b, sq_nonneg (|b|-2), abs_nonneg b]
    let d := Real.sqrt (1-(b/2)^2)
    let u : ℂ := (b/2:ℝ)+Complex.I*(d:ℝ)
    let v : ℂ := (b/2:ℝ)-Complex.I*(d:ℝ)
    have hd2 : d^2 = 1-(b/2)^2 := Real.sq_sqrt (by linarith)
    have huv : A.trace = u+v := by rw [htrace]; dsimp [u,v]; push_cast; ring
    have hprod : A.det = u*v := by
      rw [hdet]
      dsimp [u,v]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
      <;> nlinarith
    have hu : ‖u‖ = 1 := by
      rw [Complex.norm_def]
      have he : Complex.normSq u = 1 := by
        dsimp [u]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        nlinarith
      rw [he, Real.sqrt_one]
    have hv : ‖v‖ = 1 := by
      have he : v = star u := by dsimp [u,v]; simp [sub_eq_add_neg, map_ofNat]
      rw [he, norm_star, hu]
    rw [radius_of_two_roots A u v huv hprod, hu, hv]
    simp only [max_self, Real.log_one, growth, ite_eq_right hb]

def periodMatrix (f : Flux) (E φ : ℝ) : Mat₂ ℂ :=
  ordered (fun j => !![((E-2*Real.cos (2*Real.pi*frequency f*j+φ):ℝ):ℂ), -1; 1, 0]) f.q

theorem ordered_monodromy (E : ℂ) (w : ℤ → ℂ) (n : ℕ) :
    ordered (fun j : ℕ => AubryAndre.Transfer.oneStep E (w j)) n =
      AubryAndre.Periodic.monodromy E w n := by
  unfold AubryAndre.Periodic.monodromy
  induction n with
  | zero => rfl
  | succ n ih => simp only [ordered, AubryAndre.Transfer.blockProduct, ih, zero_add]

/-- Appendix A.2, Step 1: this is the literal recurrence transfer, with the
same chronological order as the periodic Chambers discriminant. -/
theorem periodMatrix_monodromy (f : Flux) (E φ : ℝ) :
    periodMatrix f E φ = AubryAndre.Periodic.monodromy (E:ℂ)
      (fun n => (AubryAndre.potential (frequency f) 1 (φ/(2*Real.pi)) n:ℂ)) f.q := by
  unfold periodMatrix
  have he : (fun j : ℕ => !![((E-2*Real.cos (2*Real.pi*frequency f*j+φ):ℝ):ℂ), -1; 1, 0]) =
      (fun j : ℕ => AubryAndre.Transfer.oneStep (E:ℂ)
        ((AubryAndre.potential (frequency f) 1 (φ/(2*Real.pi)) j):ℂ)) := by
    funext j
    rw [potential_radian]
    simp only [Int.cast_natCast, AubryAndre.Transfer.oneStep, Complex.ofReal_sub]
  rw [he]
  exact ordered_monodromy (E:ℂ)
    (fun n => (AubryAndre.potential (frequency f) 1 (φ/(2*Real.pi)) n:ℂ)) f.q

theorem periodMatrix_det (f : Flux) (E φ : ℝ) : (periodMatrix f E φ).det = 1 := by
  rw [periodMatrix_monodromy, AubryAndre.Periodic.monodromy_det]

/-- Appendix A.2, Step 1: Chambers' determinant at a fixed vertical wrap
identifies the transfer trace as P(E)-2 cos(qφ). -/
theorem periodMatrix_trace (f : Flux) (E φ : ℝ) :
    (periodMatrix f E φ).trace = (((P f).eval E-2*Real.cos (f.q*φ):ℝ):ℂ) := by
  rw [periodMatrix_monodromy]
  change AubryAndre.Periodic.discriminant _ _ _ = _
  by_cases hq : f.q = 1
  · cases f with
    | mk p q hpos hred hlt =>
      simp only at hq
      subst q
      have hp : p = 0 := by omega
      subst p
      simp [AubryAndre.Periodic.discriminant, AubryAndre.Periodic.monodromy,
        AubryAndre.Transfer.blockProduct, AubryAndre.Transfer.oneStep, P,
        eval_charpoly, scalar_apply, Matrix.det_unique, openPath,
        Matrix.trace_fin_two, potential_radian]
  · have hq2 : 2 ≤ f.q := by have := f.q_pos; omega
    -- A.2 Step 1: choose a transfer multiplier, pass through its Bloch
    -- recurrence to the finite fibre, and evaluate direct Chambers at
    -- that nonzero complex east wrap.
    exact BlockSteps.discriminant_from_chambers f hq2 E φ

theorem growth_arcosh (b : ℝ) : growth b = Real.arcosh (max 1 (|b|/2)) := by
  by_cases hb : 2 < |b|
  · rw [growth, ite_eq_left hb, max_eq_right (by linarith : (1:ℝ) ≤ |b|/2)]
    unfold Real.arcosh
    rw [show (|b|/2)^2 = (b/2)^2 by rw [div_pow, sq_abs, div_pow]]
  · rw [growth, ite_eq_right hb, max_eq_left (by linarith : |b|/2 ≤ (1:ℝ))]
    exact Real.arcosh_zero.symm

/-- The growing-root expression is continuous across the threshold, since
arcosh(1)=0; this is the threshold-continuity observation in A.2 Step 1. -/
theorem growth_continuous : Continuous growth := by
  have he : growth = fun b : ℝ => Real.arcosh (max 1 (|b|/2)) := funext growth_arcosh
  rw [he]
  exact Real.continuousOn_arcosh.comp_continuous (by fun_prop)
    (fun b => show (1:ℝ) ≤ max 1 (|b|/2) from le_max_left _ _)

/-- Uniform phase covering in A.2 Step 1. The q-fold circle covering
preserves the normalized average, including q=1. -/
theorem periodic_phase_average (F : ℝ → ℝ) (hF : Continuous F)
    (hper : Function.Periodic F (2*Real.pi)) (q : ℕ) (hq : 0 < q) :
    (∫ φ in (0:ℝ)..2*Real.pi, F ((q:ℝ)*φ)) =
      ∫ φ in (-Real.pi)..Real.pi, F φ := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  rw [intervalIntegral.integral_comp_mul_left F hq0]
  have hz := hper.intervalIntegral_add_zsmul_eq (q:ℤ) 0
    (fun a b => hF.intervalIntegrable (μ := volume) a b)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at hz
  rw [mul_zero, hz]
  simp only [smul_eq_mul, inv_mul_cancel_left₀ hq0]
  have hs := hper.intervalIntegral_add_eq 0 (-Real.pi)
  have hπ : -Real.pi+2*Real.pi = Real.pi := by ring
  simpa only [zero_add, hπ] using hs

theorem periodMatrix_growth (f : Flux) (E φ : ℝ) :
    Real.log (spectralRadius ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (periodMatrix f E φ))).toReal = growth ((P f).eval E-2*Real.cos (f.q*φ)) :=
  real_unimodular_growth _ _ (periodMatrix_trace f E φ) (periodMatrix_det f E φ)

theorem averaged_transfer_growth (f : Flux) (E : ℝ) :
    (f.q:ℝ)*((2*Real.pi*f.q)⁻¹ * ∫ φ in (0:ℝ)..2*Real.pi,
      Real.log (spectralRadius ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (periodMatrix f E φ))).toReal) =
      (2*Real.pi)⁻¹ * ∫ φ in (-Real.pi)..Real.pi, growth ((P f).eval E-2*Real.cos φ) := by
  have he : (∫ φ in (0:ℝ)..2*Real.pi,
      Real.log (spectralRadius ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (periodMatrix f E φ))).toReal) =
      ∫ φ in (0:ℝ)..2*Real.pi, growth ((P f).eval E-2*Real.cos (f.q*φ)) := by
    apply intervalIntegral.integral_congr
    intro φ _
    exact periodMatrix_growth f E φ
  rw [he]
  have hp : Function.Periodic (fun φ : ℝ => growth ((P f).eval E-2*Real.cos φ)) (2*Real.pi) := by
    intro φ
    change growth ((P f).eval E-2*Real.cos (φ+2*Real.pi)) =
      growth ((P f).eval E-2*Real.cos φ)
    rw [Real.cos_add_two_pi]
  have hav : (∫ φ in (0:ℝ)..2*Real.pi, growth ((P f).eval E-2*Real.cos (f.q*φ))) =
      ∫ φ in (-Real.pi)..Real.pi, growth ((P f).eval E-2*Real.cos φ) :=
    periodic_phase_average (fun φ : ℝ => growth ((P f).eval E-2*Real.cos φ))
      (growth_continuous.comp (by fun_prop)) hp f.q f.q_pos
  rw [hav]
  have hq0 : (f.q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt f.q_pos)
  field_simp

end HarperSquare.ProveSiteRes
