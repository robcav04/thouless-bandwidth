import HarperSquare.LayerSteps.ChordHalf
import HarperSquare.LayerSteps.LaplaceGenerating
import HarperSquare.Interfaces
import HarperSquare.ProveRates.ProductPerturbation
import HarperSquare.ProveRates.ChordBudget
import HarperSquare.ProveRates.AnalyticImplicit
import HarperSquare.ProveRates.TaylorRemainder
import HarperSquare.ProveRates.AngularFourier
import HarperSquare.ProveRates.MixedAnalytic
import HarperSquare.ProveRates.ContourSubstitution
import HarperSquare.ProveRates.OrbitRegularity
import HarperSquare.ProveRates.OrbitAnalytic
import HarperSquare.ProveRates.OrbitTime
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Analytic.IsolatedZeros
import HarperSquare.PreprintRotation

/-! §8: regular incident coordinates and the Cauchy radius.
In particular `centralW` is the exact multiplier, not its linear jet
`inputW` (Proposition 8.1, Step 1). -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology Matrix.Norms.L2Operator
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare
namespace Preprint

def incidentQ (f : Flux) (α : ℝ) : Mat₂ ℂ :=
  if Odd f.q then
    !![(zOdd f)⁻¹*(Real.cos (α/2):ℂ)^2, (Real.sin α:ℂ)/2;
       (Real.sin α:ℂ)/2, zOdd f*(Real.sin (α/2):ℂ)^2]
  else kappa f α • !![(inputZ f α)⁻¹,1;1,inputZ f α]
def centralR (f : Flux) (C : ℂ) (α : ℝ) : ℂ := 4*kappa f α*C/f.q
def centralDelta (f : Flux) (C : ℂ) (α : ℝ) : ℂ :=
  Complex.sqrt (1-centralR f C α^2/4)
def centralU (f : Flux) (C : ℂ) (α : ℝ) : ℂ :=
  centralR f C α/2+Complex.I*centralDelta f C α
def centralW (f : Flux) (C : ℂ) (α : ℝ) : ℂ :=
  centralR f C α/(2*Complex.I*(1+centralDelta f C α))
def regularRow (f : Flux) (C : ℂ) (α : ℝ) (j : ℕ) : Mat₂ ℂ :=
  centralDelta f C α • Frow f Complex.I 1 (-1) j +
    (2*C/f.q) • (incidentQ f α +
      Matrix.diagonal ![omega f^j,1]*incidentQ f α*(Matrix.diagonal ![omega f^j,1]).conjTranspose)
def regularOpen (f : Flux) (C : ℂ) (α : ℝ) : Mat₂ ℂ :=
  (f.q:ℂ)⁻¹ • ordered (fun j => regularRow f C α (j+1)) (f.q-1)
def centralJ (f : Flux) (C : ℂ) (α : ℝ) : ℂ :=
  (regularOpen f C α*incidentQ f α).trace
def centralRadius (f : Flux) : ℝ := (12*Lambda f)⁻¹
def scaledLayerTaylor (f : Flux) (ℓ : ℤ) (d : ℕ) : ℂ :=
  taylor (fun x : ℝ => B f ℓ (4*x)) d

/-- Proposition 8.1, Step 1: the norm of a rank-one incident matrix,
computed through its two Euclidean vector factors. -/
lemma outer_norm_sq (u v : Fin 2 → ℂ) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.vecMulVec u v)‖^2 =
      (∑ i, ‖u i‖^2)*(∑ i, ‖v i‖^2) := by
  let U : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 u
  let V : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (star v)
  have hlin : Matrix.toEuclideanLin (Matrix.vecMulVec u v) =
      (InnerProductSpace.rankOne ℂ U V : _ →ₗ[ℂ] _) := by
    apply Matrix.toEuclideanLin.symm.injective
    rw [LinearEquiv.symm_apply_apply, InnerProductSpace.symm_toEuclideanLin_rankOne]
    ext i j
    simp [U, V, Matrix.vecMulVec_apply]
  have hclm : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.vecMulVec u v) =
      InnerProductSpace.rankOne ℂ U V := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun L : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) => L x) hlin
  rw [hclm, InnerProductSpace.norm_rankOne, mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [U, V]

/-- Proposition 8.1, Step 1: β = i^(q-1) is imaginary at even q. -/
lemma central_beta_re (f : Flux) (hq : Even f.q) : (beta f).re = 0 := by
  have he : f.q-1 = 2*(f.q/2-1)+1 := by
    have hpos := f.q_pos
    rcases hq with ⟨n, hn⟩
    omega
  have hreal (n : ℕ) : ((-1:ℂ)^n).im = 0 := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, Complex.mul_im, ih]
  rw [beta, he, pow_add, pow_mul, Complex.I_sq, pow_one]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, hreal,
    mul_zero, zero_mul, sub_zero]

lemma incident_norm_rank (f : Flux) (α : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (incidentQ f α)‖ = 1 ∧
      (incidentQ f α).rank = 1 := by
  -- Proposition 8.1 uses Q = f fᵀ. Distribute the scalar factors
  -- between the two outer vectors; their norm product is still one.
  classical
  have hZ : ‖zOdd f‖ = 1 := by
    simp [zOdd, norm_zpow, (omega_primitive f).norm'_eq_one f.q_pos.ne']
  have hZ0 : zOdd f ≠ 0 := by intro h; simpa [h] using hZ
  have hβ : ‖beta f‖ = 1 := by simp [beta, norm_pow]
  have hnorm : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (incidentQ f α)‖^2 = 1 ∧
      ∃ u v : Fin 2 → ℂ, incidentQ f α = Matrix.vecMulVec u v := by
    by_cases hodd : Odd f.q
    · let u : Fin 2 → ℂ := ![(zOdd f)⁻¹*(Real.cos (α/2):ℂ), (Real.sin (α/2):ℂ)]
      let v : Fin 2 → ℂ := ![(Real.cos (α/2):ℂ), zOdd f*(Real.sin (α/2):ℂ)]
      have hs : Real.sin α/2 = Real.cos (α/2)*Real.sin (α/2) := by
        have hh := Real.sin_two_mul (α/2)
        rw [show 2*(α/2) = α by ring] at hh
        nlinarith
      have hsC : (Real.sin α:ℂ)/2 = (Real.cos (α/2):ℂ)*(Real.sin (α/2):ℂ) := by
        exact_mod_cast hs
      have he : incidentQ f α = Matrix.vecMulVec u v := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [incidentQ, hodd, u, v, Matrix.vecMulVec_apply,
            -Complex.ofReal_cos, -Complex.ofReal_sin]
        all_goals try rw [hsC]
        all_goals field_simp [hZ0]
        all_goals ring
      refine ⟨?_, u, v, he⟩
      rw [he, outer_norm_sq]
      simp only [u, v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, norm_mul, norm_inv, hZ, inv_one, one_mul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hh : Real.cos (α/2)^2+Real.sin (α/2)^2 = 1 := by
        nlinarith [Real.sin_sq_add_cos_sq (α/2)]
      rw [hh] <;> norm_num
    · have heven : Even f.q := (Nat.even_or_odd f.q).resolve_right hodd
      let z := inputZ f α
      have hz : ‖z‖ = 1 := by
        simp [z, inputZ, hodd, Complex.norm_exp, Complex.mul_re, central_beta_re f heven]
      have hz0 : z ≠ 0 := by intro h; simpa [h] using hz
      have hz0' : inputZ f α ≠ 0 := hz0
      have hk : ‖kappa f α‖ = 1/2 := by
        simp [kappa, hodd, norm_div, norm_mul, hβ]
      let u : Fin 2 → ℂ := ![kappa f α*z⁻¹, kappa f α]
      let v : Fin 2 → ℂ := ![1,z]
      have he : incidentQ f α = Matrix.vecMulVec u v := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [incidentQ, hodd, u, v, z, Matrix.vecMulVec_apply]
        field_simp [hz0'] <;> ring
      refine ⟨?_, u, v, he⟩
      rw [he, outer_norm_sq]
      norm_num [u, v, norm_mul, norm_inv, hz, hk, Fin.sum_univ_two]
  have hnorm' : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (incidentQ f α)‖ = 1 := by
    rcases sq_eq_one_iff.mp hnorm.1 with h | h
    · exact h
    · have hn := norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (incidentQ f α))
      linarith
  refine ⟨hnorm', ?_⟩
  obtain ⟨u, v, huv⟩ := hnorm.2
  have hrank : (incidentQ f α).rank ≤ 1 := by rw [huv]; exact Matrix.rank_vecMulVec_le u v
  have hne : incidentQ f α ≠ 0 := by
    intro hz
    simpa [hz] using hnorm'
  have hrank0 : (incidentQ f α).rank ≠ 0 := by
    intro h
    have hr : LinearMap.range (incidentQ f α).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp h
    have hl : (incidentQ f α).mulVecLin = 0 := LinearMap.range_eq_bot.mp hr
    apply hne
    ext i j
    have he : ((incidentQ f α) *ᵥ Pi.single j 1) i = 0 := by
      change ((incidentQ f α).mulVecLin (Pi.single j 1)) i = 0
      rw [hl]
      rfl
    simpa using he
  omega

/-- Proposition 8.1, Step 1: contract the frozen pure-exchange product
with the incident matrix, retaining the one-channel states. -/
lemma centralJ_zero (f : Flux) (α : ℝ) : centralJ f 0 α = 1 := by
  have hrow (j : ℕ) : regularRow f 0 α j = Frow f Complex.I 1 (-1) j := by
    simp [regularRow, centralDelta, centralR]
  have hopen : regularOpen f 0 α = O f Complex.I 1 := by
    simp only [regularOpen, O, openOver, Frow, hrow]
  rw [centralJ, hopen]
  have hZ : zOdd f ≠ 0 := zpow_ne_zero _ (omega_ne_zero f)
  by_cases hodd : Odd f.q
  · rw [prop12_open_odd f hodd]
    have hh : Real.cos (α/2)^2+Real.sin (α/2)^2 = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (α/2)]
    simpa [incidentQ, hodd, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
      div_eq_mul_inv, mul_assoc, hZ] using congrArg Complex.ofReal hh
  · have heven : Even f.q := (Nat.even_or_odd f.q).resolve_right hodd
    rw [prop12_open_even f heven]
    have hβ : beta f ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    simp [incidentQ, hodd, kappa, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
    field_simp [hβ]
    <;> ring

/-- Proposition 8.1, Step 2: the two displayed expressions for u and 1/u. -/
lemma centralU_inverse (f : Flux) (C : ℂ) (α : ℝ) :
    centralU f C α ≠ 0 ∧
      (centralU f C α)⁻¹ = centralR f C α/2-Complex.I*centralDelta f C α := by
  have hd : centralDelta f C α^2 = 1-centralR f C α^2/4 :=
    Complex.cpow_nat_inv_pow _ (by decide : (2:ℕ) ≠ 0)
  have hm : centralU f C α*(centralR f C α/2-Complex.I*centralDelta f C α) = 1 := by
    calc
      _ = centralR f C α^2/4+centralDelta f C α^2 := by
        dsimp [centralU]
        linear_combination -(centralDelta f C α)^2*Complex.I_sq
      _ = 1 := by linear_combination hd
  have hu : centralU f C α ≠ 0 := by intro h; rw [h, zero_mul] at hm; norm_num at hm
  refine ⟨hu, ?_⟩
  apply mul_left_cancel₀ hu
  rw [mul_inv_cancel₀ hu, hm]

/-- Proposition 8.1, regular-coordinate discussion: Q = κ Q₀ away
from the one-channel states; their regular extension was treated above. -/
lemma incidentQ_regular (f : Flux) (α : ℝ) (hk : kappa f α ≠ 0) :
    inputZ f α ≠ 0 ∧ incidentQ f α =
      kappa f α • (!![(inputZ f α)⁻¹,1;1,inputZ f α] : Mat₂ ℂ) := by
  by_cases hodd : Odd f.q
  · have hZ : zOdd f ≠ 0 := zpow_ne_zero _ (omega_ne_zero f)
    have hs : Real.sin α = 2*Real.sin (α/2)*Real.cos (α/2) := by
      simpa only [show 2*(α/2) = α by ring] using Real.sin_two_mul (α/2)
    have hsin : Real.sin α ≠ 0 := by intro h; apply hk; simp [kappa, hodd, h]
    have hS : Real.sin (α/2) ≠ 0 := by intro h; apply hsin; rw [hs, h]; ring
    have hC : Real.cos (α/2) ≠ 0 := by intro h; apply hsin; rw [hs, h]; ring
    have hS' : (Real.sin (α/2):ℂ) ≠ 0 := by exact_mod_cast hS
    have hC' : (Real.cos (α/2):ℂ) ≠ 0 := by exact_mod_cast hC
    refine ⟨?_, ?_⟩
    · simp only [inputZ, if_pos hodd, Complex.ofReal_div]
      exact mul_ne_zero hZ (div_ne_zero hS' hC')
    · ext i j
      fin_cases i <;> fin_cases j <;>
      simp [incidentQ, inputZ, kappa, hodd, hs, Matrix.smul_apply,
          -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
        field_simp [hZ, hS', hC'] <;> ring
  · exact ⟨by simp [inputZ, hodd, Complex.exp_ne_zero], by simp [incidentQ, hodd]⟩

/-- Proposition 8.1, Step 2, equation (8.2): the regular row is the
cleared transfer row wherever the incident ratio is an ordinary coordinate. -/
lemma regularRow_matches (f : Flux) (C : ℂ) (α : ℝ) (hk : kappa f α ≠ 0) (j : ℕ) :
    regularRow f C α j = Frow f (centralU f C α) (inputZ f α) (-1) j := by
  obtain ⟨hz, hQ⟩ := incidentQ_regular f α hk
  have hU := centralU_inverse f C α
  have hq : (f.q:ℂ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have hω : omega f^j ≠ 0 := pow_ne_zero _ (omega_ne_zero f)
  have hstar : star (omega f^j) = (omega f^j)⁻¹ :=
    (Complex.inv_eq_conj (LayerProofs.omega_power_norm f j)).symm
  unfold regularRow
  rw [hQ, prop12_row_at_I]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Frow, rowOver, div_eq_mul_inv, hU.2]
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, hstar]
  all_goals dsimp [centralU, centralR]
  all_goals field_simp [hq, hz, hω]
  all_goals ring

/-- Proposition 8.1, Step 2: multiply the regular row identities. -/
lemma regularOpen_matches (f : Flux) (C : ℂ) (α : ℝ) (hk : kappa f α ≠ 0) :
    regularOpen f C α = O f (centralU f C α) (inputZ f α) := by
  simp only [regularOpen, regularRow_matches f C α hk, O, openOver, Frow]

lemma central_level (f : Flux) (C : ℂ) (α : ℝ) (hk : kappa f α ≠ 0) :
    D f (centralU f C α) (inputZ f α) = 4*C*centralJ f C α := by
  -- Proposition 8.1, Step 2: substitute F₀=(4C/q)Q into the cut trace.
  obtain ⟨hz, hQ⟩ := incidentQ_regular f α hk
  obtain ⟨hu, hinv⟩ := centralU_inverse f C α
  have hcut := prop6b_open f (centralU f C α) (inputZ f α) hu hz
  have hoff : (O f (centralU f C α) (inputZ f α)) 1 0 =
      (O f (centralU f C α) (inputZ f α)) 0 1 := congrFun (congrFun hcut.1 0) 1
  have hJ : centralJ f C α = kappa f α*S f (centralU f C α) (inputZ f α) := by
    rw [centralJ, regularOpen_matches f C α hk, hQ]
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, hoff, S]
    ring
  have hr : r (centralU f C α) = centralR f C α := by
    rw [r, hinv, centralU]
    ring
  rw [hcut.2.2, hr, hJ]
  have hq : (f.q:ℂ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  dsimp [centralR]
  field_simp [hq]
  <;> ring

/-- Proposition 8.1: smooth incident matrix, exact coordinate equations,
and normalization at C=0, including the odd one-channel states. -/
theorem central_coordinates (f : Flux) (α : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (incidentQ f α)‖ = 1 ∧
    (incidentQ f α).rank = 1 ∧
    centralJ f 0 α = 1 ∧
    (kappa f α ≠ 0 → ∀ C : ℂ, ‖C‖ < centralRadius f →
      D f (centralU f C α) (inputZ f α) = 4*C*centralJ f C α) := by
  -- Proposition 8.1, Steps 1–2: rank-one unit incident matrix, frozen
  -- contraction, then the exact regular-row/cut-trace identity.
  obtain ⟨hn, hr⟩ := incident_norm_rank f α
  exact ⟨hn, hr, centralJ_zero f α, fun hk C _ => central_level f C α hk⟩

/-- Proposition 8.2, Step 3: the angular factor bound. -/
lemma central_kappa_bound (f : Flux) (α : ℝ) : ‖kappa f α‖ ≤ 1/2 := by
  -- Proposition 8.2, Step 3: the angular factor has modulus at most 1/2.
  by_cases ho : Odd f.q
  · simp only [kappa, if_pos ho, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat]
    have hh := abs_le.mpr ⟨Real.neg_one_le_sin α, Real.sin_le_one α⟩
    norm_num at *
    linarith
  · simp [kappa, ho, norm_div, norm_mul, beta, norm_pow]

lemma central_radius_bounds (f : Flux) :
    0 < centralRadius f ∧ centralRadius f / (f.q:ℝ) ≤ 1/12 := by
  -- Proposition 8.2, Step 3: Λ=1+log q ≥ 1 and q ≥ 1.
  have hq : (1:ℝ) ≤ f.q := by exact_mod_cast f.q_pos
  have hL : 1 ≤ Lambda f := by
    have := Real.log_nonneg hq
    dsimp [Lambda]
    linarith
  have hp : 0 < 12*Lambda f := by linarith
  have hρ : centralRadius f ≤ 1/12 := by
    dsimp [centralRadius]
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ) < 12)
      (by linarith)
  refine ⟨inv_pos.mpr hp, ?_⟩
  exact (div_le_self (inv_nonneg.mpr hp.le) hq).trans hρ

lemma central_sqrt_right (z : ℂ) : 0 ≤ (Complex.sqrt z).re := by
  -- The branch used in Proposition 8.2 is the principal square root.
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

lemma central_delta_plus (f : Flux) (C : ℂ) (α : ℝ) :
    1 ≤ ‖1+centralDelta f C α‖ := by
  have hh := central_sqrt_right (1-centralR f C α^2/4)
  have hr := Complex.re_le_norm (1+centralDelta f C α)
  simp only [Complex.add_re, Complex.one_re] at hr
  change 0 ≤ (centralDelta f C α).re at hh
  linarith

lemma central_delta_distance (f : Flux) (C : ℂ) (α : ℝ) :
    ‖centralDelta f C α-1‖ ≤ ‖centralR f C α‖^2/4 := by
  -- Proposition 8.2, Step 3: rationalise Δ−1 by Δ+1.
  have hd : centralDelta f C α^2 = 1-centralR f C α^2/4 :=
    Complex.cpow_nat_inv_pow _ (by decide : (2:ℕ) ≠ 0)
  have he : (centralDelta f C α-1)*(1+centralDelta f C α) =
      -(centralR f C α^2/4) := by
    linear_combination hd
  have hn := congrArg norm he
  simp only [norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_ofNat] at hn
  calc
    ‖centralDelta f C α-1‖ ≤
        ‖centralDelta f C α-1‖*‖1+centralDelta f C α‖ :=
      le_mul_of_one_le_right (norm_nonneg _) (central_delta_plus f C α)
    _ = _ := hn

lemma central_r_bound (f : Flux) (C : ℂ) (α : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) :
    ‖centralR f C α‖ ≤ 2*(centralRadius f/(f.q:ℝ)) := by
  -- Proposition 8.2, Step 3: r=4κC/q and |κ|≤1/2.
  have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  simp only [centralR, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  apply (div_le_iff₀ hq).mpr
  have hh := mul_le_mul (central_kappa_bound f α) hC (norm_nonneg C) (by norm_num)
  have hcancel : 2*(centralRadius f/(f.q:ℝ))*(f.q:ℝ) = 2*centralRadius f := by field_simp
  rw [hcancel]
  nlinarith

lemma central_delta_scaled (f : Flux) (C : ℂ) (α : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) :
    ‖centralDelta f C α-1‖ ≤ (centralRadius f/(f.q:ℝ))^2 := by
  -- Keep the q⁻² factor before summing the q−1 row perturbations.
  have hr := central_r_bound f C α hC
  have hs := mul_self_le_mul_self (norm_nonneg (centralR f C α)) hr
  have hd := central_delta_distance f C α
  nlinarith

lemma central_scalar_bounds (f : Flux) (C : ℂ) (α : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) :
    ‖centralW f C α‖ ≤ centralRadius f/f.q ∧
    centralRadius f/f.q ≤ 1/12 ∧
    3/4 ≤ ‖centralDelta f C α‖ ∧
    ‖2*centralW f C α/(1-centralW f C α)‖ ≤ 4*centralRadius f/f.q := by
  -- Proposition 8.2, Step 3 and Remark 8.3: the scalar estimates;
  -- the open-product contraction estimate is treated separately.
  have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  obtain ⟨hρ, hρq⟩ := central_radius_bounds f
  have hrat : 0 ≤ centralRadius f/(f.q:ℝ) := div_nonneg hρ.le hq.le
  have hr : ‖centralR f C α‖ ≤ 2*(centralRadius f/(f.q:ℝ)) := by
    simp only [centralR, norm_div, norm_mul, Complex.norm_ofNat,
      Complex.norm_natCast]
    apply (div_le_iff₀ hq).mpr
    have hh := mul_le_mul (central_kappa_bound f α) hC (norm_nonneg C) (by norm_num)
    have hcancel : 2*(centralRadius f/(f.q:ℝ))*(f.q:ℝ) = 2*centralRadius f := by
      field_simp
    rw [hcancel]
    nlinarith
  have hrs : ‖centralR f C α‖ ≤ 1/6 := by linarith
  have hd : ‖centralDelta f C α-1‖ ≤ 1/144 := by
    have hs := mul_self_le_mul_self (norm_nonneg (centralR f C α)) hrs
    have hh := central_delta_distance f C α
    nlinarith
  have hδ : 3/4 ≤ ‖centralDelta f C α‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (centralDelta f C α)
    rw [norm_one, norm_sub_rev] at hh
    linarith
  have hp := central_delta_plus f C α
  have hwp : ‖centralW f C α‖ ≤ ‖centralR f C α‖/2 := by
    simp only [centralW, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by linarith)
  have hw : ‖centralW f C α‖ ≤ centralRadius f/(f.q:ℝ) := by
    linarith
  refine ⟨hw, hρq, hδ, ?_⟩
  have hden : 1/2 ≤ ‖1-centralW f C α‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (centralW f C α)
    rw [norm_one] at hh
    linarith
  calc
    ‖2*centralW f C α/(1-centralW f C α)‖ =
        2*‖centralW f C α‖/‖1-centralW f C α‖ := by simp [norm_div, norm_mul]
    _ ≤ 2*(centralRadius f/(f.q:ℝ))/(1/2) :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) hden
    _ = _ := by ring

lemma incident_outer (f : Flux) (α : ℝ) :
    ∃ u v : Fin 2 → ℂ, incidentQ f α = Matrix.vecMulVec u v := by
  -- Proposition 8.1, Step 1: the globally regular outer factors also
  -- give the rank-one contraction used in Proposition 8.2, Step 3.
  have hZ : ‖zOdd f‖ = 1 := by
    simp [zOdd, norm_zpow, (omega_primitive f).norm'_eq_one f.q_pos.ne']
  have hZ0 : zOdd f ≠ 0 := by intro h; simpa [h] using hZ
  by_cases hodd : Odd f.q
  · refine ⟨![(zOdd f)⁻¹*(Real.cos (α/2):ℂ), (Real.sin (α/2):ℂ)],
      ![(Real.cos (α/2):ℂ), zOdd f*(Real.sin (α/2):ℂ)], ?_⟩
    have hs : Real.sin α/2 = Real.cos (α/2)*Real.sin (α/2) := by
      have hh := Real.sin_two_mul (α/2)
      rw [show 2*(α/2) = α by ring] at hh
      nlinarith
    have hsC : (Real.sin α:ℂ)/2 = (Real.cos (α/2):ℂ)*(Real.sin (α/2):ℂ) := by
      exact_mod_cast hs
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [incidentQ, hodd, Matrix.vecMulVec_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
    all_goals try rw [hsC]
    all_goals field_simp [hZ0]
    all_goals ring
  · have heven : Even f.q := (Nat.even_or_odd f.q).resolve_right hodd
    have hz : ‖inputZ f α‖ = 1 := by
      simp [inputZ, hodd, Complex.norm_exp, Complex.mul_re, central_beta_re f heven]
    have hz0 : inputZ f α ≠ 0 := by intro h; simpa [h] using hz
    refine ⟨![kappa f α*(inputZ f α)⁻¹, kappa f α], ![1,inputZ f α], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [incidentQ, hodd, Matrix.vecMulVec_apply]
    field_simp [hz0] <;> ring

lemma incident_trace_bound (f : Flux) (α : ℝ) (A : Mat₂ ℂ) :
    ‖(A*incidentQ f α).trace‖ ≤ ‖A‖ := by
  -- Proposition 8.2, Step 3: the unit rank-one incident contraction.
  obtain ⟨u, v, huv⟩ := incident_outer f α
  have hn : ‖incidentQ f α‖ = 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact (incident_norm_rank f α).1
  have hh := trace_mul_outer_bound A u v
  simpa only [← huv, hn, mul_one] using hh

lemma regular_normalized_product (f : Flux) (C : ℂ) (α : ℝ) :
    regularOpen f C α = ordered (fun j => (chord f (j+1):ℂ)⁻¹ •
      regularRow f C α (j+1)) (f.q-1) := by
  -- Proposition 8.2, Step 3: divide each factor by its chord;
  -- the product of these positive chords is exactly q.
  symm
  rw [LayerProofs.ordered_scalar]
  have hp : (∏ j ∈ Finset.range (f.q-1), (chord f (j+1):ℂ)) = (f.q:ℂ) := by
    exact_mod_cast prop1_chord_product f
  rw [Finset.prod_inv_distrib, hp]
  rfl

lemma regular_row_perturbation (f : Flux) (C : ℂ) (α : ℝ) (j : ℕ)
    (hj : 0 < j) (hjq : j < f.q) :
    ‖(chord f j:ℂ)⁻¹ • regularRow f C α j-
      (chord f j:ℂ)⁻¹ • Frow f Complex.I 1 (-1) j‖ ≤
      ‖centralDelta f C α-1‖+4*‖C‖/((f.q:ℝ)*chord f j) := by
  -- Proposition 8.2, Step 3: apply the regular row decomposition;
  -- diagonal unitary conjugation preserves the incident norm.
  have hh : 0 < chord f j := LayerProofs.chord_positive f j hj hjq
  have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  let U : Mat₂ ℂ := Matrix.diagonal ![omega f^j,1]
  have hU : ‖U‖ ≤ 1 := by
    dsimp [U]
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    fin_cases i <;> simp [LayerProofs.omega_power_norm,
      (omega_primitive f).norm'_eq_one f.q_pos.ne']
  have hUs : ‖U.conjTranspose‖ ≤ 1 := by
    change ‖star U‖ ≤ 1
    simpa only [norm_star] using hU
  have hQ : ‖incidentQ f α‖ = 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact (incident_norm_rank f α).1
  have hconj : ‖U*incidentQ f α*U.conjTranspose‖ ≤ 1 := by
    calc
      _ ≤ ‖U‖*‖incidentQ f α‖*‖U.conjTranspose‖ := norm_mul_le_of_le (norm_mul_le _ _) le_rfl
      _ ≤ 1 := by rw [hQ]; nlinarith [norm_nonneg U, norm_nonneg U.conjTranspose]
  have hsum : ‖incidentQ f α+U*incidentQ f α*U.conjTranspose‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [hQ]; linarith)
  have hbase : ‖(chord f j:ℂ)⁻¹ • Frow f Complex.I 1 (-1) j‖ = 1 :=
    CStarRing.norm_of_mem_unitary (LayerProofs.normalized_exchange_unitary f 1 j hh)
  have he : (chord f j:ℂ)⁻¹ • regularRow f C α j-
      (chord f j:ℂ)⁻¹ • Frow f Complex.I 1 (-1) j =
      (centralDelta f C α-1) • ((chord f j:ℂ)⁻¹ • Frow f Complex.I 1 (-1) j)+
      ((2*C/f.q)/(chord f j:ℂ)) • (incidentQ f α+U*incidentQ f α*U.conjTranspose) := by
    dsimp [regularRow, U]
    module
  rw [he]
  calc
    _ ≤ ‖(centralDelta f C α-1) • ((chord f j:ℂ)⁻¹ • Frow f Complex.I 1 (-1) j)‖+
        ‖((2*C/f.q)/(chord f j:ℂ)) • (incidentQ f α+U*incidentQ f α*U.conjTranspose)‖ := norm_add_le _ _
    _ = ‖centralDelta f C α-1‖+
        (2*‖C‖/(f.q:ℝ)/chord f j)*‖incidentQ f α+U*incidentQ f α*U.conjTranspose‖ := by
      simp only [norm_smul] at hbase ⊢
      rw [hbase]
      simp [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, abs_of_pos hh]
    _ ≤ ‖centralDelta f C α-1‖+(2*‖C‖/(f.q:ℝ)/chord f j)*2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = _ := by ring

lemma regular_perturbation_budget (f : Flux) (C : ℂ) (α : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) :
    (∑ j ∈ Finset.range (f.q-1),
      ‖(chord f (j+1):ℂ)⁻¹ • regularRow f C α (j+1)-
        (chord f (j+1):ℂ)⁻¹ • Frow f Complex.I 1 (-1) (j+1)‖) < 1/5 := by
  -- Proposition 8.2, Step 3: sum the row errors and use the chord
  -- permutation/harmonic budget. Keep the q⁻² square-root error.
  have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  have hq1 : (1:ℝ) ≤ f.q := by exact_mod_cast f.q_pos
  have hL : 1 ≤ Lambda f := by
    have := Real.log_nonneg hq1
    dsimp [Lambda]
    linarith
  have hLp : 0 < Lambda f := by linarith
  have hρ := (central_radius_bounds f).1
  have hρle : centralRadius f ≤ 1/12 := by
    dsimp [centralRadius]
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ) < 12) (by linarith)
  have hfirst : ((f.q-1:ℕ):ℝ)*(centralRadius f/(f.q:ℝ))^2 ≤ 1/144 := by
    have hnq : ((f.q-1:ℕ):ℝ) ≤ (f.q:ℝ) := by exact_mod_cast Nat.sub_le f.q 1
    have hqq : ((f.q-1:ℕ):ℝ) ≤ (f.q:ℝ)^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hqq (sq_nonneg (centralRadius f/(f.q:ℝ)))
    have he : (f.q:ℝ)^2*(centralRadius f/(f.q:ℝ))^2 = centralRadius f^2 := by field_simp
    rw [he] at hh
    have hs := mul_self_le_mul_self hρ.le hρle
    nlinarith
  have hsecond : (4*centralRadius f/(f.q:ℝ))*
      (∑ j ∈ Finset.range (f.q-1), (chord f (j+1))⁻¹) ≤ 1/6 := by
    calc
      _ ≤ (4*centralRadius f/(f.q:ℝ))*((f.q:ℝ)/2*Lambda f) :=
        mul_le_mul_of_nonneg_left (LayerSteps.central_chord_budget_half f) (by positivity)
      _ = _ := by dsimp [centralRadius]; field_simp [hq.ne', hLp.ne'] <;> ring
  calc
    _ ≤ ∑ j ∈ Finset.range (f.q-1),
        ((centralRadius f/(f.q:ℝ))^2+
          (4*centralRadius f/(f.q:ℝ))*(chord f (j+1))⁻¹) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjq : j+1 < f.q := by have := Finset.mem_range.mp hj; omega
      have hcpos := LayerProofs.chord_positive f (j+1) (by omega) hjq
      apply (regular_row_perturbation f C α (j+1) (by omega) hjq).trans
      apply add_le_add (central_delta_scaled f C α hC)
      have hh := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 4))
        (mul_nonneg hq.le hcpos.le)
      simpa only [div_eq_mul_inv, _root_.mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using hh
    _ = ((f.q-1:ℕ):ℝ)*(centralRadius f/(f.q:ℝ))^2+
        (4*centralRadius f/(f.q:ℝ))*
          (∑ j ∈ Finset.range (f.q-1), (chord f (j+1))⁻¹) := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 1/144+1/6 := add_le_add hfirst hsecond
    _ < 1/5 := by norm_num

lemma centralJ_distance (f : Flux) (C : ℂ) (α : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) : ‖centralJ f C α-1‖ < 1/4 := by
  -- Proposition 8.2, Step 3: expand about the normalized unitary rows,
  -- then contract the product error with the unit rank-one matrix Q.
  let A : ℕ → Mat₂ ℂ := fun j => (chord f (j+1):ℂ)⁻¹ • regularRow f C α (j+1)
  let B : ℕ → Mat₂ ℂ := fun j => (chord f (j+1):ℂ)⁻¹ • Frow f Complex.I 1 (-1) (j+1)
  have hB (j : ℕ) (hj : j < f.q-1) : ‖B j‖ ≤ 1 := by
    exact (CStarRing.norm_of_mem_unitary (LayerProofs.normalized_exchange_unitary f 1 (j+1)
      (LayerProofs.chord_positive f (j+1) (by omega) (by omega)))).le
  have hbudget : (∑ j ∈ Finset.range (f.q-1), ‖A j-B j‖) ≤ 1/5 :=
    (regular_perturbation_budget f C α hC).le
  have hp := ordered_small_perturbation A B (f.q-1) hB hbudget
  have hzero : regularOpen f 0 α = ordered B (f.q-1) := by
    rw [regular_normalized_product]
    congr 1
    funext j
    simp [B, regularRow, centralDelta, centralR]
  have hprod : ‖regularOpen f C α-regularOpen f 0 α‖ < 1/4 := by
    rw [regular_normalized_product f C α, hzero]
    exact hp
  have he : centralJ f C α-1 =
      ((regularOpen f C α-regularOpen f 0 α)*incidentQ f α).trace := by
    rw [sub_mul, Matrix.trace_sub]
    change centralJ f C α-1 = centralJ f C α-centralJ f 0 α
    rw [centralJ_zero]
  rw [he]
  exact (incident_trace_bound f α _).trans_lt hprod

lemma central_delta_analytic (f : Flux) (C : ℂ) (α : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) :
    AnalyticAt ℂ (fun z => centralDelta f z α) C := by
  -- Proposition 8.2, Step 3: the radicand stays in the slit plane,
  -- so the chosen square root is holomorphic near the closed C disk.
  have hr := central_r_bound f C α hC
  have hρ := (central_radius_bounds f).2
  have hrs : ‖centralR f C α‖ ≤ 1/6 := by linarith
  have hs : ‖-(centralR f C α^2/4)‖ < 1 := by
    rw [norm_neg, norm_div, norm_pow, Complex.norm_ofNat]
    have hh := mul_self_le_mul_self (norm_nonneg (centralR f C α)) hrs
    nlinarith
  have hslit := Complex.mem_slitPlane_of_norm_lt_one hs
  rw [← sub_eq_add_neg] at hslit
  have hp : AnalyticAt ℂ (fun z : ℂ => 1-centralR f z α^2/4) C := by
    unfold centralR
    fun_prop
  exact ((Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane) _ hslit).comp
    (f := fun z : ℂ => 1-centralR f z α^2/4) hp

lemma centralJ_analytic (f : Flux) (C : ℂ) (α : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) : AnalyticAt ℂ (fun z => centralJ f z α) C := by
  -- Proposition 8.2, Step 3: finite products and the incident contraction
  -- preserve holomorphy of the regular rows.
  have hδ := central_delta_analytic f C α hC
  have hlin : AnalyticAt ℂ (fun z : ℂ => 2*z/(f.q:ℂ)) C := by fun_prop
  have hrow (n : ℕ) (i j : Fin 2) :
      AnalyticAt ℂ (fun z => regularRow f z α n i j) C := by
    simp only [regularRow, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hδ.mul analyticAt_const).add (hlin.mul analyticAt_const)
  have hprod (i j : Fin 2) : AnalyticAt ℂ
      (fun z => ordered (fun n => regularRow f z α (n+1)) (f.q-1) i j) C :=
    LayerProofs.ordered_entry_analytic _ C (fun n i j => hrow (n+1) i j) _ i j
  change AnalyticAt ℂ (fun z => ∑ i : Fin 2, ∑ j : Fin 2,
    ((f.q:ℂ)⁻¹*ordered (fun n => regularRow f z α (n+1)) (f.q-1) i j)*incidentQ f α j i) C
  exact Finset.analyticAt_fun_sum _ (fun i _ =>
    Finset.analyticAt_fun_sum _ (fun j _ =>
      (analyticAt_const.mul (hprod i j)).mul analyticAt_const))

lemma central_coefficient_analytic (f : Flux) (α : ℝ) (m d : ℕ) :
    AnalyticOnNhd ℂ (fun C => (2/(1+centralDelta f C α))^m /
      (centralDelta f C α*centralJ f C α^(d+1))) (Metric.closedBall 0 (centralRadius f)) := by
  -- Proposition 8.2, Step 3: the exact function to which Cauchy's
  -- coefficient estimate is applied is holomorphic on the stated disk.
  intro C hC
  have hc : ‖C‖ ≤ centralRadius f := by simpa only [Metric.mem_closedBall, dist_zero_right] using hC
  have hδ := central_delta_analytic f C α hc
  have hJ := centralJ_analytic f C α hc
  have hp : 1+centralDelta f C α ≠ 0 := by
    intro hh
    have ht := central_delta_plus f C α
    rw [hh, norm_zero] at ht
    linarith
  have hδ0 : centralDelta f C α ≠ 0 := by
    intro hh
    have ht := (central_scalar_bounds f C α hc).2.2.1
    rw [hh, norm_zero] at ht
    norm_num at ht
  have hJ0 : centralJ f C α ≠ 0 := by
    intro hh
    have ht := centralJ_distance f C α hc
    norm_num [hh] at ht
  exact ((analyticAt_const.div (analyticAt_const.add hδ) hp).pow m).div
    (hδ.mul (hJ.pow (d+1))) (mul_ne_zero hδ0 (pow_ne_zero _ hJ0))

lemma central_coefficient_majorant (f : Flux) (C : ℂ) (α : ℝ) (m d : ℕ)
    (hC : ‖C‖ ≤ centralRadius f) :
    ‖(2/(1+centralDelta f C α))^m /
      (centralDelta f C α*centralJ f C α^(d+1))‖ ≤
        (2:ℝ)^m*(4/3:ℝ)^(d+2) := by
  -- Proposition 8.2, Step 3: the coefficient integrand is bounded by
  -- 2^m(4/3)^(d+2) on the entire Cauchy disk.
  have hδ := (central_scalar_bounds f C α hC).2.2.1
  have hJ : (3/4:ℝ) ≤ ‖centralJ f C α‖ := by
    have hj := centralJ_distance f C α hC
    have ht := norm_sub_norm_le (1:ℂ) (centralJ f C α)
    rw [norm_one, norm_sub_rev] at ht
    linarith
  have hnum : ‖2/(1+centralDelta f C α)‖ ≤ 2 := by
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_self (by norm_num) (central_delta_plus f C α)
  have hden : (3/4:ℝ)^(d+2) ≤ ‖centralDelta f C α‖*‖centralJ f C α‖^(d+1) := by
    calc
      _ = (3/4:ℝ)*(3/4:ℝ)^(d+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul hδ (pow_le_pow_left₀ (by norm_num) hJ _)
        (by positivity) (norm_nonneg _)
  rw [norm_div, norm_pow, norm_mul, norm_pow]
  calc
    _ ≤ (2:ℝ)^m/(3/4:ℝ)^(d+2) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hnum _)
        (by positivity) hden
    _ = _ := by rw [div_eq_mul_inv, ← inv_pow]; norm_num

lemma central_cauchy_bound (f : Flux) (α : ℝ) (m d n : ℕ) :
    ‖complexCoeff (fun C => (2/(1+centralDelta f C α))^m /
      (centralDelta f C α*centralJ f C α^(d+1))) n‖ ≤
        ((2:ℝ)^m*(4/3:ℝ)^(d+2))/centralRadius f^n := by
  -- Proposition 8.2, Step 3: Cauchy's estimate at exactly the printed
  -- radius, applied to the holomorphic coefficient integrand.
  have hρ := (central_radius_bounds f).1
  have hf := (central_coefficient_analytic f α m d).differentiableOn.diffContOnCl_ball subset_rfl
  have hn := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hf
    (fun C hC => central_coefficient_majorant f C α m d
      (by have hh : ‖C‖ = centralRadius f := by
            simpa only [Metric.mem_sphere, dist_zero_right] using hC
          exact hh.le))
  unfold complexCoeff
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mpr
  calc
    _ ≤ (Nat.factorial n:ℝ)*((2:ℝ)^m*(4/3:ℝ)^(d+2))/centralRadius f^n := hn
    _ = _ := by ring

/-! Proposition 8.1, Step 3: complexify the incident angle before applying
the analytic implicit function theorem. On real angles these are precisely
the regular coordinates above; no singular channel ratio is used here. -/
def complexKappa (f : Flux) (a : ℂ) : ℂ :=
  if Odd f.q then Complex.sin a/2 else 1/(2*beta f)

def complexIncident (f : Flux) (a : ℂ) : Mat₂ ℂ :=
  if Odd f.q then
    !![(zOdd f)⁻¹*Complex.cos (a/2)^2, Complex.sin a/2;
       Complex.sin a/2, zOdd f*Complex.sin (a/2)^2]
  else complexKappa f a •
    !![Complex.exp (-(beta f*a)),1;1,Complex.exp (beta f*a)]

def complexCentralR (f : Flux) (p : ℂ × ℂ) : ℂ := 4*complexKappa f p.2*p.1/f.q
def complexCentralDelta (f : Flux) (p : ℂ × ℂ) : ℂ :=
  Complex.sqrt (1-complexCentralR f p^2/4)
def complexRegularRow (f : Flux) (p : ℂ × ℂ) (j : ℕ) : Mat₂ ℂ :=
  complexCentralDelta f p • Frow f Complex.I 1 (-1) j+
    (2*p.1/f.q) • (complexIncident f p.2+
      Matrix.diagonal ![omega f^j,1]*complexIncident f p.2*
        (Matrix.diagonal ![omega f^j,1]).conjTranspose)
def complexCentralJ (f : Flux) (p : ℂ × ℂ) : ℂ :=
  (((f.q:ℂ)⁻¹ • ordered (fun j => complexRegularRow f p (j+1)) (f.q-1))*
    complexIncident f p.2).trace

lemma complexKappa_real (f : Flux) (a : ℝ) : complexKappa f a = kappa f a := by
  by_cases ho : Odd f.q <;> simp [complexKappa, kappa, ho, Complex.ofReal_sin]

lemma complexIncident_real (f : Flux) (a : ℝ) : complexIncident f a = incidentQ f a := by
  by_cases ho : Odd f.q
  · simp [complexIncident, incidentQ, ho, Complex.ofReal_sin, Complex.ofReal_cos]
  · simp [complexIncident, incidentQ, ho, complexKappa_real, inputZ, Complex.exp_neg]

lemma complexCentralJ_real (f : Flux) (C : ℂ) (a : ℝ) :
    complexCentralJ f (C,a) = centralJ f C a := by
  simp only [complexCentralJ, centralJ, regularOpen]
  congr 2
  · congr 1
    funext j
    simp [complexRegularRow, regularRow, complexCentralDelta, centralDelta,
      complexCentralR, centralR, complexKappa_real, complexIncident_real]
  · exact complexIncident_real f a

lemma complex_kappa_analytic (f : Flux) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun s : ℂ × ℂ => complexKappa f s.2) p := by
  by_cases ho : Odd f.q
  · simp only [complexKappa, if_pos ho]
    exact (Complex.analyticAt_sin.comp (f := fun s : ℂ × ℂ => s.2) analyticAt_snd).div_const
  · simp only [complexKappa, if_neg ho]
    exact analyticAt_const

lemma complex_incident_entry_analytic (f : Flux) (p : ℂ × ℂ) (i j : Fin 2) :
    AnalyticAt ℂ (fun s : ℂ × ℂ => complexIncident f s.2 i j) p := by
  by_cases ho : Odd f.q
  · simp only [complexIncident, if_pos ho]
    have ha : AnalyticAt ℂ (fun s : ℂ × ℂ => s.2/2) p := analyticAt_snd.div_const
    have hcos := Complex.analyticAt_cos.comp (f := fun s : ℂ × ℂ => s.2/2) ha
    have hsin := Complex.analyticAt_sin.comp (f := fun s : ℂ × ℂ => s.2/2) ha
    have hs : AnalyticAt ℂ (fun s : ℂ × ℂ => Complex.sin s.2) p :=
      Complex.analyticAt_sin.comp (f := fun s : ℂ × ℂ => s.2) analyticAt_snd
    fin_cases i <;> fin_cases j
    · exact analyticAt_const.mul (hcos.pow 2)
    · exact hs.div_const
    · exact hs.div_const
    · exact analyticAt_const.mul (hsin.pow 2)
  · have hk := complex_kappa_analytic f p
    have hb : AnalyticAt ℂ (fun s : ℂ × ℂ => beta f*s.2) p := analyticAt_const.mul analyticAt_snd
    have hn := hb.neg.cexp'
    have hp := hb.cexp'
    fin_cases i <;> fin_cases j
    · simpa [complexIncident, ho] using! hk.mul hn
    · simpa [complexIncident, ho] using hk
    · simpa [complexIncident, ho] using hk
    · simpa [complexIncident, ho] using! hk.mul hp

set_option backward.isDefEq.respectTransparency false in
lemma complex_central_joint_analytic (f : Flux) (a : ℂ) :
    AnalyticAt ℂ (complexCentralJ f) (0,a) := by
  have hr : AnalyticAt ℂ (complexCentralR f) (0,a) :=
    ((analyticAt_const.mul (complex_kappa_analytic f (0,a))).mul analyticAt_fst).div_const
  have hp : AnalyticAt ℂ (fun p => 1-complexCentralR f p^2/4) (0,a) :=
    analyticAt_const.sub ((hr.pow 2).div_const)
  have hδ : AnalyticAt ℂ (complexCentralDelta f) (0,a) := by
    have hs : AnalyticAt ℂ Complex.sqrt (1:ℂ) :=
      (Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane) _ (by norm_num)
    exact hs.comp_of_eq hp (by simp [complexCentralR])
  have hrow (n : ℕ) (i j : Fin 2) :
      AnalyticAt ℂ (fun p => complexRegularRow f p n i j) (0,a) := by
    let U : Mat₂ ℂ := Matrix.diagonal ![omega f^n,1]
    have hlin : AnalyticAt ℂ (fun p : ℂ × ℂ => 2*p.1/(f.q:ℂ)) (0,a) :=
      (analyticAt_const.mul analyticAt_fst).div_const
    have hconj : AnalyticAt ℂ (fun p : ℂ × ℂ =>
        (U*complexIncident f p.2*U.conjTranspose) i j) (0,a) := by
      simp only [Matrix.mul_apply]
      exact Finset.analyticAt_fun_sum _ (fun k _ =>
        (Finset.analyticAt_fun_sum _ (fun l _ =>
          analyticAt_const.mul (complex_incident_entry_analytic f (0,a) l k))).mul analyticAt_const)
    have hsum := (complex_incident_entry_analytic f (0,a) i j).add hconj
    have hF : AnalyticAt ℂ (fun _p : ℂ × ℂ => Frow f Complex.I 1 (-1) n i j) (0,a) :=
      analyticAt_const
    have hb : AnalyticAt ℂ (fun p => complexCentralDelta f p*Frow f Complex.I 1 (-1) n i j) (0,a) := by
      simpa only [Pi.mul_apply] using! hδ.mul hF
    simpa only [complexRegularRow, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, U] using!
      hb.add (hlin.mul hsum)
  have hprod (i j : Fin 2) : AnalyticAt ℂ
      (fun p => ordered (fun n => complexRegularRow f p (n+1)) (f.q-1) i j) (0,a) :=
    ordered_parameter_analytic _ (0,a) (fun n i j => hrow (n+1) i j) _ i j
  change AnalyticAt ℂ (fun p => ∑ i : Fin 2, ∑ j : Fin 2,
    ((f.q:ℂ)⁻¹*ordered (fun n => complexRegularRow f p (n+1)) (f.q-1) i j)*
      complexIncident f p.2 j i) (0,a)
  exact Finset.analyticAt_fun_sum _ (fun i _ => Finset.analyticAt_fun_sum _ (fun j _ =>
    (analyticAt_const.mul (hprod i j)).mul (complex_incident_entry_analytic f (0,a) j i)))

lemma central_local_implicit (f : Flux) (a : ℝ) :
    ∃ C : ℂ × ℂ → ℂ, C (0,a) = 0 ∧ AnalyticAt ℂ C (0,a) ∧
      (∀ᶠ p in 𝓝 ((0:ℂ),(a:ℂ)), p.1 = C p*complexCentralJ f (C p,p.2)) ∧
      ∀ᶠ p in 𝓝 (((0:ℂ),(a:ℂ)),(0:ℂ)),
        p.1.1 = p.2*complexCentralJ f (p.2,p.1.2) ↔ C p.1 = p.2 := by
  -- Proposition 8.1, Step 3: ∂C(C J)=1 at C=0, so the analytic
  -- implicit function theorem gives a unique local graph with the angle
  -- among its parameters. Uniformity will use the compact angle circle.
  let F : (ℂ × ℂ) × ℂ → ℂ := fun p => p.2*complexCentralJ f (p.2,p.1.2)-p.1.1
  have hJ : AnalyticAt ℂ (complexCentralJ f) (0,(a:ℂ)) := complex_central_joint_analytic f a
  have hfst : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => p.1) ((0,a),0) := analyticAt_fst
  have hfa : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => p.1.2) ((0,a),0) :=
    analyticAt_snd.comp (f := fun p : (ℂ × ℂ) × ℂ => p.1) hfst
  have hfx : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => p.1.1) ((0,a),0) :=
    analyticAt_fst.comp (f := fun p : (ℂ × ℂ) × ℂ => p.1) hfst
  have hm : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => (p.2,p.1.2)) ((0,a),0) :=
    analyticAt_snd.prod hfa
  have hF : AnalyticAt ℂ F ((0,a),0) :=
    (analyticAt_snd.mul (hJ.comp_of_eq hm rfl)).sub hfx
  have hJ0 : complexCentralJ f (0,(a:ℂ)) = 1 := by rw [complexCentralJ_real, centralJ_zero]
  have hJl : AnalyticAt ℂ (fun C : ℂ => complexCentralJ f (C,a)) 0 :=
    hJ.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hd : HasDerivAt (fun C : ℂ => F ((0,a),C)) 1 0 := by
    have hh := (hasDerivAt_id (0:ℂ)).mul hJl.differentiableAt.hasDerivAt
    simpa [F, hJ0] using! hh
  obtain ⟨C,hC,hCa,hCe,hCu⟩ := complex_analytic_simple_root F ((0:ℂ),(a:ℂ)) 0 1
    hF (by simp [F]) hd one_ne_zero
  refine ⟨C,hC,hCa,?_,?_⟩
  · filter_upwards [hCe] with p hp
    exact (sub_eq_zero.mp hp).symm
  · filter_upwards [hCu] with p hp
    change (p.2*complexCentralJ f (p.2,p.1.2)-p.1.1 = 0 ↔ C p.1 = p.2) at hp
    constructor
    · intro he
      apply hp.mp
      rw [← he, sub_self]
    · intro he
      exact (sub_eq_zero.mp (hp.mpr he)).symm

lemma central_beta_values (f : Flux) (hq : Even f.q) :
    beta f = Complex.I ∨ beta f = -Complex.I := by
  have he : f.q-1 = 2*(f.q/2-1)+1 := by
    have hpos := f.q_pos
    rcases hq with ⟨n,hn⟩
    omega
  have hs : (((-1:ℂ)^(f.q/2-1))^2) = 1 := by
    rw [← pow_mul, Nat.mul_comm _ 2, pow_mul]
    norm_num
  rcases sq_eq_one_iff.mp hs with h | h
  · left
    simp [beta, he, pow_add, pow_mul, Complex.I_sq, h]
  · right
    simp [beta, he, pow_add, pow_mul, Complex.I_sq, h]

lemma central_input_periodic (f : Flux) :
    Function.Periodic (inputZ f) (2*Real.pi) := by
  -- Proposition 8.1: the incident angle is a coordinate on R/(2πZ).
  intro a
  by_cases ho : Odd f.q
  · simp [inputZ, ho, show (a+2*Real.pi)/2 = a/2+Real.pi by ring,
      Real.sin_add_pi, Real.cos_add_pi]
  · have he : Even f.q := (Nat.even_or_odd f.q).resolve_right ho
    have hb : Complex.exp (beta f*(2*Real.pi:ℝ)) = 1 := by
      rcases central_beta_values f he with h | h
      · rw [h, show Complex.I*(2*Real.pi:ℝ) = 2*Real.pi*Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I]
      · rw [h, show -Complex.I*(2*Real.pi:ℝ) = -(2*Real.pi*Complex.I) by push_cast; ring,
          Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    simp only [inputZ, if_neg ho, Complex.ofReal_add, mul_add, Complex.exp_add, hb, mul_one]

lemma central_kappa_periodic (f : Flux) :
    Function.Periodic (kappa f) (2*Real.pi) := by
  intro a
  by_cases ho : Odd f.q <;> simp [kappa, ho, Real.sin_add_two_pi]

lemma incident_periodic (f : Flux) : Function.Periodic (incidentQ f) (2*Real.pi) := by
  intro a
  by_cases ho : Odd f.q
  · simp [incidentQ, ho, show (a+2*Real.pi)/2 = a/2+Real.pi by ring,
      Real.sin_add_pi, Real.cos_add_pi, Real.sin_add_two_pi]
  · simp only [incidentQ, if_neg ho, central_kappa_periodic f a, central_input_periodic f a]

lemma centralJ_periodic (f : Flux) (C : ℂ) :
    Function.Periodic (centralJ f C) (2*Real.pi) := by
  intro a
  have hrow (j : ℕ) : regularRow f C (a+2*Real.pi) j = regularRow f C a j := by
    simp only [regularRow, centralDelta, centralR, central_kappa_periodic f a, incident_periodic f a]
  simp only [centralJ, regularOpen, hrow, incident_periodic f a]

lemma central_uniform_root_unique (f : Flux) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, ∀ x c d : ℂ,
      ‖x‖ < r → ‖c‖ < r → ‖d‖ < r →
      c*centralJ f c a = x → d*centralJ f d a = x → c = d := by
  -- Proposition 8.1, Step 3: local uniqueness along the compact zero
  -- section gives one common uniqueness neighborhood on the angle circle.
  have hlocal (a : ℝ) (_ : a ∈ Icc 0 (2*Real.pi)) :
      ∃ g : ℂ × ℝ → ℂ, ∀ᶠ p : (ℂ × ℝ) × ℂ in 𝓝 ((0,a),0),
        p.2*centralJ f p.2 p.1.2 = p.1.1 ↔ g p.1 = p.2 := by
    obtain ⟨C,_,_,_,hu⟩ := central_local_implicit f a
    refine ⟨fun p => C (p.1,p.2), ?_⟩
    have hm : Tendsto (fun p : (ℂ × ℝ) × ℂ => ((p.1.1,(p.1.2:ℂ)),p.2))
        (𝓝 ((0,a),0)) (𝓝 (((0:ℂ),(a:ℂ)),(0:ℂ))) :=
      (show Continuous (fun p : (ℂ × ℝ) × ℂ => ((p.1.1,(p.1.2:ℂ)),p.2)) from by fun_prop).continuousAt.tendsto
    filter_upwards [hm.eventually hu] with p hp
    rw [complexCentralJ_real] at hp
    exact eq_comm.trans hp
  obtain ⟨r,hr,hu⟩ := compact_root_uniqueness
    (fun c a => c*centralJ f c a) (Icc 0 (2*Real.pi)) isCompact_Icc hlocal
  refine ⟨r,hr,fun a x c d hx hc hd he hf => ?_⟩
  have hT : 0 < 2*Real.pi := by positivity
  let b := toIcoMod hT 0 a
  have hb : b ∈ Icc 0 (2*Real.pi) := by
    have hh := toIcoMod_mem_Ico' hT a
    exact ⟨hh.1, hh.2.le⟩
  have hp (z : ℂ) : z*centralJ f z b = z*centralJ f z a := by
    dsimp [b]
    rw [← self_sub_toIcoDiv_zsmul hT 0 a, (centralJ_periodic f z).sub_zsmul_eq]
  exact hu b hb x c d hx hc hd ((hp c).trans he) ((hp d).trans hf)

def CentralBranchAt (f : Flux) (r : ℝ) (x : ℂ) (a : ℝ) : Prop :=
  ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (x,a) ∧ ‖G (x,a)‖ < r ∧
    ∀ᶠ p : ℂ × ℝ in 𝓝 (x,a), ‖G (p.1,p.2)‖ < r ∧
      p.1 = G (p.1,p.2)*centralJ f (G (p.1,p.2)) p.2

lemma central_branch_near_zero (f : Flux) (r : ℝ) (hr : 0 < r) (a : ℝ) :
    ∀ᶠ p : ℂ × ℝ in 𝓝 (0,a), CentralBranchAt f r p.1 p.2 := by
  -- Proposition 8.1, Step 3: shrink a local analytic inverse so that
  -- all nearby points admit an analytic branch in the common root ball.
  obtain ⟨G,hG,hGa,hGe,_⟩ := central_local_implicit f a
  have hn : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,(a:ℂ)), ‖G p‖ < r :=
    hGa.continuousAt.norm.eventually_lt_const (by simpa only [hG, norm_zero] using hr)
  have hall : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,(a:ℂ)),
      AnalyticAt ℂ G p ∧ ‖G p‖ < r ∧ p.1 = G p*complexCentralJ f (G p,p.2) := by
    filter_upwards [hGa.eventually_analyticAt, hn, hGe] with p ha hn he
    exact ⟨ha,hn,he⟩
  obtain ⟨V,hV,hVo,hVm⟩ := eventually_nhds_iff.mp hall
  have hm : Continuous (fun p : ℂ × ℝ => (p.1,(p.2:ℂ))) := by fun_prop
  filter_upwards [hm.continuousAt.tendsto.eventually (hVo.mem_nhds hVm)] with p hp
  refine ⟨G,(hV _ hp).1,(hV _ hp).2.1,?_⟩
  filter_upwards [hm.continuousAt.tendsto.eventually (hVo.mem_nhds hp)] with q hq
  have hq' := hV _ hq
  exact ⟨hq'.2.1,by simpa only [complexCentralJ_real] using hq'.2.2⟩

lemma central_branch_translate (f : Flux) (r : ℝ) (x : ℂ) (a : ℝ) (n : ℤ)
    (h : CentralBranchAt f r x (a-n*(2*Real.pi))) : CentralBranchAt f r x a := by
  -- Uniqueness is assembled on a fundamental interval; translate the
  -- local analytic witnesses back along the periodic incident angle.
  obtain ⟨G,hGa,hGn,hGe⟩ := h
  let t : ℝ := n*(2*Real.pi)
  let H : ℂ × ℂ → ℂ := fun p => G (p.1,p.2-(t:ℂ))
  have he : ((a-t:ℝ):ℂ) = (a:ℂ)-(t:ℂ) := by push_cast; rfl
  have ha : AnalyticAt ℂ H (x,a) := by
    have hm : AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1,p.2-(t:ℂ))) (x,a) :=
      analyticAt_fst.prod (analyticAt_snd.sub analyticAt_const)
    exact hGa.comp_of_eq hm (by
      change (x,(a:ℂ)-(t:ℂ)) = (x,((a-t:ℝ):ℂ))
      rw [he])
  have hn : ‖H (x,a)‖ < r := by
    change ‖G (x,((a-t:ℝ):ℂ))‖ < r at hGn
    simpa only [H, he] using hGn
  refine ⟨H,ha,hn,?_⟩
  have hm : Tendsto (fun p : ℂ × ℝ => (p.1,p.2-t)) (𝓝 (x,a)) (𝓝 (x,a-t)) :=
    (show Continuous (fun p : ℂ × ℝ => (p.1,p.2-t)) from by fun_prop).continuousAt.tendsto
  filter_upwards [hm.eventually hGe] with p hp
  simp only [Complex.ofReal_sub] at hp
  have hper : centralJ f (G (p.1,p.2-t)) (p.2-t) = centralJ f (G (p.1,p.2-t)) p.2 :=
    (centralJ_periodic f _).sub_int_mul_eq n
  rw [hper] at hp
  simpa only [H, Complex.ofReal_sub] using hp

lemma central_uniform_branches (f : Flux) (r : ℝ) (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, ∀ x : ℂ, ‖x‖ < ε → CentralBranchAt f r x a := by
  -- Proposition 8.1, Step 3: compactness of the circle gives a common
  -- level neighborhood, while the local witnesses remain jointly analytic.
  obtain ⟨ε,hε,hu⟩ := compact_uniform_near_zero (Icc 0 (2*Real.pi)) isCompact_Icc
    (fun x a => CentralBranchAt f r x a) (fun a _ => central_branch_near_zero f r hr a)
  refine ⟨ε,hε,fun a x hx => ?_⟩
  have hT : 0 < 2*Real.pi := by positivity
  let n : ℤ := toIcoDiv hT 0 a
  have hb : a-n*(2*Real.pi) ∈ Icc 0 (2*Real.pi) := by
    have hh := sub_toIcoDiv_zsmul_mem_Ico hT 0 a
    rw [zsmul_eq_mul] at hh
    exact ⟨hh.1,by simpa only [zero_add] using hh.2.le⟩
  exact central_branch_translate f r x a n (hu _ hb x hx)

lemma central_inverse_family (f : Flux) :
    ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ r ≤ centralRadius f ∧
      ∃ C : ℂ → ℝ → ℂ,
        (∀ x, Function.Periodic (C x) (2*Real.pi)) ∧
        (∀ a, C 0 a = 0) ∧
        (∀ x a, ‖x‖ < ε → ‖C x a‖ < r ∧ x = C x a*centralJ f (C x a) a) ∧
        (∀ a, AnalyticOnNhd ℂ (C · a) (Metric.ball 0 ε)) ∧
        (∀ p : ℝ × ℝ, |p.1| < ε → AnalyticAt ℝ (fun b : ℝ × ℝ => C b.1 b.2) p) := by
  -- Proposition 8.1, Step 3: choose the unique small root on a common
  -- neighborhood. Agreement with the local implicit branches glues the
  -- complex and real analytic graphs, including the seam of the angle circle.
  classical
  obtain ⟨r₀,hr₀,hu⟩ := central_uniform_root_unique f
  let r := min r₀ (centralRadius f/2)
  have hρ : 0 < centralRadius f := (central_radius_bounds f).1
  have hr : 0 < r := lt_min hr₀ (by positivity)
  have hrr : r ≤ r₀ := min_le_left _ _
  have hrρ : r ≤ centralRadius f := (min_le_right _ _).trans (by linarith [(central_radius_bounds f).1])
  obtain ⟨ε₀,hε₀,hB₀⟩ := central_uniform_branches f r hr
  let ε := min ε₀ r
  have hε : 0 < ε := lt_min hε₀ hr
  have hεr : ε ≤ r₀ := (min_le_right _ _).trans hrr
  have hB (a : ℝ) (x : ℂ) (hx : ‖x‖ < ε) : CentralBranchAt f r x a :=
    hB₀ a x (hx.trans_le (min_le_left _ _))
  let C : ℂ → ℝ → ℂ := fun x a =>
    if hx : ‖x‖ < ε then (Classical.choose (hB a x hx)) (x,a) else 0
  have hroot (x : ℂ) (a : ℝ) (hx : ‖x‖ < ε) :
      ‖C x a‖ < r ∧ x = C x a*centralJ f (C x a) a := by
    have hh := Classical.choose_spec (hB a x hx)
    dsimp [C]
    rw [dif_pos hx]
    exact ⟨hh.2.1,hh.2.2.self_of_nhds.2⟩
  have hagree (x : ℂ) (a : ℝ) (hx : ‖x‖ < ε)
      (G : ℂ × ℂ → ℂ)
      (hGe : ∀ᶠ p : ℂ × ℝ in 𝓝 (x,a), ‖G (p.1,p.2)‖ < r ∧
        p.1 = G (p.1,p.2)*centralJ f (G (p.1,p.2)) p.2) :
      ∀ᶠ p : ℂ × ℝ in 𝓝 (x,a), C p.1 p.2 = G (p.1,p.2) := by
    have hn : ∀ᶠ p : ℂ × ℝ in 𝓝 (x,a), ‖p.1‖ < ε :=
      continuousAt_fst.norm.eventually_lt_const hx
    filter_upwards [hn,hGe] with p hp hq
    obtain ⟨hc,he⟩ := hroot p.1 p.2 hp
    exact hu p.2 p.1 _ _ (hp.trans_le hεr) (hc.trans_le hrr) (hq.1.trans_le hrr) he.symm hq.2.symm
  refine ⟨ε,r,hε,hr,hrρ,C,?_,?_,hroot,?_,?_⟩
  · intro x a
    by_cases hx : ‖x‖ < ε
    · obtain ⟨hc,he⟩ := hroot x (a+2*Real.pi) hx
      obtain ⟨hd,hf⟩ := hroot x a hx
      rw [centralJ_periodic f _ a] at he
      exact hu a x _ _ (hx.trans_le hεr) (hc.trans_le hrr) (hd.trans_le hrr) he.symm hf.symm
    · simp only [C, dif_neg hx]
  · intro a
    have hz : ‖(0:ℂ)‖ < ε := by simpa only [norm_zero] using hε
    obtain ⟨hc,he⟩ := hroot 0 a hz
    exact hu a 0 _ 0 (by simpa only [norm_zero] using hr₀) (hc.trans_le hrr)
      (by simpa only [norm_zero] using hr₀) he.symm (by simp)
  · intro a x hx
    have hxn : ‖x‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    obtain ⟨G,hGa,_,hGe⟩ := hB a x hxn
    have ha : AnalyticAt ℂ (fun y : ℂ => G (y,a)) x :=
      hGa.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hm : Tendsto (fun y : ℂ => (y,a)) (𝓝 x) (𝓝 (x,a)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    have heq : (fun y : ℂ => C y a) =ᶠ[𝓝 x] (fun y : ℂ => G (y,a)) :=
      hm.eventually (hagree x a hxn G hGe)
    exact ha.congr heq.symm
  · intro p hp
    have hpx : ‖(p.1:ℂ)‖ < ε := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hp
    obtain ⟨G,hGa,_,hGe⟩ := hB p.2 p.1 hpx
    have hGR : AnalyticAt ℝ G ((p.1:ℂ),(p.2:ℂ)) := hGa.restrictScalars
    have h₁ : AnalyticAt ℝ (fun b : ℝ × ℝ => (b.1:ℂ)) p :=
      (Complex.ofRealCLM.analyticAt _).comp (f := fun b : ℝ × ℝ => b.1) analyticAt_fst
    have h₂ : AnalyticAt ℝ (fun b : ℝ × ℝ => (b.2:ℂ)) p :=
      (Complex.ofRealCLM.analyticAt _).comp (f := fun b : ℝ × ℝ => b.2) analyticAt_snd
    have ha : AnalyticAt ℝ (fun b : ℝ × ℝ => G (b.1,b.2)) p := hGR.comp_of_eq (h₁.prod h₂) rfl
    have hm : Tendsto (fun b : ℝ × ℝ => ((b.1:ℂ),b.2)) (𝓝 p) (𝓝 ((p.1:ℂ),p.2)) :=
      (show Continuous (fun b : ℝ × ℝ => ((b.1:ℂ),b.2)) from by fun_prop).continuousAt.tendsto
    have heq : (fun b : ℝ × ℝ => C b.1 b.2) =ᶠ[𝓝 p] (fun b : ℝ × ℝ => G (b.1,b.2)) :=
      hm.eventually (hagree p.1 p.2 hpx G hGe)
    exact ha.congr heq.symm

set_option backward.isDefEq.respectTransparency false in
lemma complex_central_joint_regular (f : Flux) (p : ℂ × ℂ)
    (hδ : AnalyticAt ℂ (complexCentralDelta f) p) : AnalyticAt ℂ (complexCentralJ f) p := by
  -- Proposition 8.1, Steps 2–3: joint analyticity of the regular
  -- product wherever the chosen square-root branch is analytic.
  have hrow (n : ℕ) (i j : Fin 2) : AnalyticAt ℂ (fun q => complexRegularRow f q n i j) p := by
    let U : Mat₂ ℂ := Matrix.diagonal ![omega f^n,1]
    have hlin : AnalyticAt ℂ (fun q : ℂ × ℂ => 2*q.1/(f.q:ℂ)) p :=
      (analyticAt_const.mul analyticAt_fst).div_const
    have hconj : AnalyticAt ℂ (fun q : ℂ × ℂ =>
        (U*complexIncident f q.2*U.conjTranspose) i j) p := by
      simp only [Matrix.mul_apply]
      exact Finset.analyticAt_fun_sum _ (fun k _ =>
        (Finset.analyticAt_fun_sum _ (fun l _ =>
          analyticAt_const.mul (complex_incident_entry_analytic f p l k))).mul analyticAt_const)
    have hsum := (complex_incident_entry_analytic f p i j).add hconj
    have hF : AnalyticAt ℂ (fun _q : ℂ × ℂ => Frow f Complex.I 1 (-1) n i j) p := analyticAt_const
    have hb : AnalyticAt ℂ (fun q => complexCentralDelta f q*Frow f Complex.I 1 (-1) n i j) p := by
      simpa only [Pi.mul_apply] using! hδ.mul hF
    simpa only [complexRegularRow, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, U] using!
      hb.add (hlin.mul hsum)
  have hprod (i j : Fin 2) : AnalyticAt ℂ
      (fun q => ordered (fun n => complexRegularRow f q (n+1)) (f.q-1) i j) p :=
    ordered_parameter_analytic _ p (fun n i j => hrow (n+1) i j) _ i j
  change AnalyticAt ℂ (fun q => ∑ i : Fin 2, ∑ j : Fin 2,
    ((f.q:ℂ)⁻¹*ordered (fun n => complexRegularRow f q (n+1)) (f.q-1) i j)*
      complexIncident f q.2 j i) p
  exact Finset.analyticAt_fun_sum _ (fun i _ => Finset.analyticAt_fun_sum _ (fun j _ =>
    (analyticAt_const.mul (hprod i j)).mul (complex_incident_entry_analytic f p j i)))

set_option backward.isDefEq.respectTransparency false in
lemma complex_central_delta_regular (f : Flux) (C : ℂ) (a : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) :
    AnalyticAt ℂ (complexCentralDelta f) (C,(a:ℂ)) := by
  -- Proposition 8.1, Step 3: the regular product stays analytic through
  -- the one-channel angles; only the singular channel ratio is omitted.
  have hr : AnalyticAt ℂ (complexCentralR f) (C,(a:ℂ)) :=
    ((analyticAt_const.mul (complex_kappa_analytic f (C,a))).mul analyticAt_fst).div_const
  have hp : AnalyticAt ℂ (fun p => 1-complexCentralR f p^2/4) (C,(a:ℂ)) :=
    analyticAt_const.sub ((hr.pow 2).div_const)
  have hrnorm : ‖complexCentralR f (C,(a:ℂ))‖ ≤ 1/6 := by
    have hh := central_r_bound f C a hC
    have hb := (central_radius_bounds f).2
    have he : complexCentralR f (C,(a:ℂ)) = centralR f C a := by
      simp [complexCentralR, centralR, complexKappa_real]
    rw [he]
    linarith
  have hs : ‖-(complexCentralR f (C,(a:ℂ))^2/4)‖ < 1 := by
    rw [norm_neg, norm_div, norm_pow, Complex.norm_ofNat]
    have hh := mul_self_le_mul_self (norm_nonneg _) hrnorm
    nlinarith
  have hslit := Complex.mem_slitPlane_of_norm_lt_one hs
  rw [← sub_eq_add_neg] at hslit
  exact
    ((Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane) _ hslit).comp
      (f := fun p : ℂ × ℂ => 1-complexCentralR f p^2/4) hp

lemma centralJ_angle_analytic (f : Flux) (C : ℂ) (a : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) : AnalyticAt ℝ (centralJ f C) a := by
  have hδ := complex_central_delta_regular f C a hC
  have hJ : AnalyticAt ℝ (complexCentralJ f) (C,(a:ℂ)) :=
    (complex_central_joint_regular f (C,a) hδ).restrictScalars
  have hm : AnalyticAt ℝ (fun b : ℝ => (C,(b:ℂ))) a :=
    analyticAt_const.prod (Complex.ofRealCLM.analyticAt _)
  have he : centralJ f C = fun b : ℝ => complexCentralJ f (C,(b:ℂ)) := by
    funext b
    exact (complexCentralJ_real f C b).symm
  rw [he]
  exact hJ.comp_of_eq hm rfl

lemma central_kappa_conj (f : Flux) (a : ℝ) :
    conj (kappa f a) = if Odd f.q then kappa f a else -kappa f a := by
  -- Proposition 8.1, Step 3: κ is real at odd q and imaginary at even q.
  by_cases ho : Odd f.q
  · simp only [kappa, if_pos ho, Complex.conj_ofReal]
  · have he : Even f.q := (Nat.even_or_odd f.q).resolve_right ho
    have hb : conj (beta f) = -beta f := by
      apply Complex.ext <;> simp [central_beta_re f he]
    simp [kappa, ho, map_div₀, map_mul, map_ofNat, hb]

lemma central_r_conj_real (f : Flux) (C a : ℝ) :
    conj (centralR f C a) = if Odd f.q then centralR f C a else -centralR f C a := by
  by_cases ho : Odd f.q <;>
    simp [centralR, map_div₀, map_mul, map_ofNat, central_kappa_conj, ho] <;> ring

lemma central_delta_conj_real (f : Flux) (C a : ℝ)
    (hC : ‖(C:ℂ)‖ ≤ centralRadius f) : conj (centralDelta f C a) = centralDelta f C a := by
  -- Proposition 8.1, Step 3: for real C the radicand is positive real
  -- in both parity classes, so the chosen square root is positive real.
  let z : ℂ := 1-centralR f C a^2/4
  have hr : conj (centralR f C a^2) = centralR f C a^2 := by
    rw [map_pow, central_r_conj_real]
    split_ifs <;> simp
  have hz : conj z = z := by simp [z, map_sub, map_div₀, map_ofNat, hr]
  have hzi : z.im = 0 := by
    have hh := congrArg Complex.im hz
    simp only [Complex.conj_im] at hh
    linarith
  have hrr := central_r_bound f C a hC
  have hρ := (central_radius_bounds f).2
  have hsmall : ‖centralR f C a‖ ≤ 1/6 := by linarith
  have hn : ‖centralR f C a^2/4‖ ≤ 1/144 := by
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    have hh := mul_self_le_mul_self (norm_nonneg _) hsmall
    nlinarith
  have hzr : 0 < z.re := by
    have hh := Complex.re_le_norm (centralR f C a^2/4)
    change 0 < (1-centralR f C a^2/4).re
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have he : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hzi]
  have hroot : centralDelta f C a = (Real.sqrt z.re:ℂ) := by
    change Complex.sqrt z = _
    rw [he]
    exact Complex.sqrt_of_nonneg (by exact_mod_cast hzr.le)
  simp only [hroot, Complex.conj_ofReal]

lemma complex_reflection_central_real (f : Flux) (C a : ℝ)
    (hC : ‖(C:ℂ)‖ ≤ centralRadius f) :
    complexReflection f (centralU f C a,inputZ f a) = (centralU f C a,inputZ f a) := by
  -- Proposition 8.1, Step 3: the regular real graph is in the fixed
  -- locus of complex reflection (in either parity).
  have hδ := central_delta_conj_real f C a hC
  have hr := central_r_conj_real f C a
  have hZ : ‖zOdd f‖ = 1 := by
    simp [zOdd, norm_zpow, (omega_primitive f).norm'_eq_one f.q_pos.ne']
  have hZ0 : zOdd f ≠ 0 := by intro h; simpa [h] using hZ
  have hZc : conj (zOdd f) = (zOdd f)⁻¹ := by
    apply mul_left_cancel₀ hZ0
    exact (LayerProofs.scalar_mul_star _ hZ).trans (mul_inv_cancel₀ hZ0).symm
  by_cases ho : Odd f.q
  · have hu : conj (centralU f C a) = (centralU f C a)⁻¹ := by
      rw [(centralU_inverse f C a).2]
      simp [centralU, map_add, map_mul, map_div₀, map_ofNat, hδ, hr, ho] <;> ring
    simp only [complexReflection, if_pos ho, hu, inv_inv, Prod.mk.injEq, true_and]
    simp only [inputZ, if_pos ho, map_mul, Complex.conj_ofReal, hZc]
    field_simp [hZ0] <;> ring
  · have he : Even f.q := (Nat.even_or_odd f.q).resolve_right ho
    have hz : ‖inputZ f a‖ = 1 := by
      simp [inputZ, ho, Complex.norm_exp, Complex.mul_re, central_beta_re f he]
    have hz0 : inputZ f a ≠ 0 := by intro h; simpa [h] using hz
    have hzc : conj (inputZ f a) = (inputZ f a)⁻¹ := by
      apply mul_left_cancel₀ hz0
      exact (LayerProofs.scalar_mul_star _ hz).trans (mul_inv_cancel₀ hz0).symm
    have hu : -conj (centralU f C a) = centralU f C a := by
      simp [centralU, map_add, map_mul, map_div₀, map_ofNat, hδ, hr, ho] <;> ring
    simp [complexReflection, ho, hu, hzc]

lemma centralJ_conj_real_regular (f : Flux) (C a : ℝ)
    (hC : ‖(C:ℂ)‖ ≤ centralRadius f) (hk : kappa f a ≠ 0) :
    conj (centralJ f C a) = centralJ f C a := by
  -- Proposition 8.1, Step 3: reflection makes the cut trace, hence J,
  -- real on the real regular coordinates.
  by_cases hc : C = 0
  · subst C
    simp [centralJ_zero]
  have hu := (centralU_inverse f C a).1
  have hz := (incidentQ_regular f a hk).1
  have hd := (reflection_identities f (centralU f C a) (inputZ f a) hu hz).2.2.2.1
  have hf := complex_reflection_central_real f C a hC
  change D f (complexReflection f (centralU f C a,inputZ f a)).1
    (complexReflection f (centralU f C a,inputZ f a)).2 =
      conj (D f (centralU f C a) (inputZ f a)) at hd
  rw [hf, central_level f (C:ℂ) a hk] at hd
  have hCc : (C:ℂ) ≠ 0 := by exact_mod_cast hc
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hCc)
  simpa only [map_mul, map_ofNat, Complex.conj_ofReal, mul_assoc] using hd.symm

lemma centralJ_conj_real (f : Flux) (C a : ℝ)
    (hC : ‖(C:ℂ)‖ ≤ centralRadius f) : conj (centralJ f C a) = centralJ f C a := by
  -- Proposition 8.1, Step 3: continuity extends the reflection identity
  -- across the discrete odd-q one-channel angles.
  have hz : {b : ℝ | kappa f b = 0}.Countable := by
    by_cases ho : Odd f.q
    · apply (countable_range (fun n : ℤ => (n:ℝ)*Real.pi)).mono
      intro b hb
      have hh : (Real.sin b/2:ℝ) = 0 := by
        have hκ := hb
        simp only [Set.mem_setOf_eq, kappa, if_pos ho] at hκ
        exact_mod_cast hκ
      have hs : Real.sin b = 0 := by linarith
      exact Real.sin_eq_zero_iff.mp hs
    · have he : {b : ℝ | kappa f b = 0} = ∅ := by
        ext b
        simp [kappa, ho, beta, Complex.I_ne_zero]
      rw [he]
      exact countable_empty
  have hd := Set.Countable.dense_compl ℝ hz
  have hJ : Continuous (centralJ f (C:ℂ)) :=
    continuous_iff_continuousAt.mpr (fun b => (centralJ_angle_analytic f C b hC).continuousAt)
  let S : Set ℝ := {b | conj (centralJ f C b) = centralJ f C b}
  have hS : IsClosed S := isClosed_eq (Complex.continuous_conj.comp hJ) hJ
  have hsub : {b : ℝ | kappa f b = 0}ᶜ ⊆ S := by
    intro b hb
    exact centralJ_conj_real_regular f C b hC hb
  have hall := hS.closure_subset_iff.mpr hsub
  rw [hd.closure_eq] at hall
  exact hall (mem_univ a)

set_option backward.isDefEq.respectTransparency false in
lemma centralJ_conj_complex (f : Flux) (C : ℂ) (a : ℝ)
    (hC : ‖C‖ < centralRadius f) : conj (centralJ f C a) = centralJ f (conj C) a := by
  -- Proposition 8.1, Step 3: the holomorphic J has real values on a
  -- real interval. Analytic uniqueness gives its conjugation symmetry,
  -- which will make the unique inverse graph real on real levels.
  let H : ℂ → ℂ := fun z => conj (centralJ f (conj z) a)
  have hρ := (central_radius_bounds f).1
  have hJ : AnalyticOnNhd ℂ (fun z => centralJ f z a) (Metric.ball 0 (centralRadius f)) := by
    intro z hz
    exact centralJ_analytic f z a (by
      exact (show ‖z‖ < centralRadius f by simpa only [Metric.mem_ball, dist_zero_right] using hz).le)
  have hH : AnalyticOnNhd ℂ H (Metric.ball 0 (centralRadius f)) := by
    apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
    intro z hz
    have hz' : conj z ∈ Metric.ball (0:ℂ) (centralRadius f) := by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hz
    have hh := (hJ (conj z) hz').differentiableAt.conj_conj
    have hh' : DifferentiableAt ℂ H z := by
      simpa only [H, Function.comp_apply, Complex.conj_conj] using! hh
    exact hh'.differentiableWithinAt
  have hzero : (0:ℝ) ∈ closure (Ioo 0 (centralRadius f)) := by
    rw [closure_Ioo (ne_of_lt hρ)]
    exact ⟨le_rfl,hρ.le⟩
  have hc : (0:ℂ) ∈ closure (Complex.ofReal '' Ioo 0 (centralRadius f)) := by
    simpa only [Complex.ofReal_zero] using mem_closure_image
      (show ContinuousAt Complex.ofReal (0:ℝ) from Complex.continuous_ofReal.continuousAt) hzero
  have hsub : Complex.ofReal '' Ioo 0 (centralRadius f) ⊆
      {z : ℂ | H z = centralJ f z a} \ {(0:ℂ)} := by
    rintro z ⟨t,ht,rfl⟩
    refine ⟨?_,?_⟩
    · have htC : ‖(t:ℂ)‖ ≤ centralRadius f := by
        simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2.le
      change conj (centralJ f (conj (t:ℂ)) a) = centralJ f (t:ℂ) a
      rw [Complex.conj_ofReal]
      exact centralJ_conj_real f t a htC
    · simpa only [Set.mem_singleton_iff, Complex.ofReal_eq_zero] using ne_of_gt ht.1
  have hid := hH.eqOn_of_preconnected_of_mem_closure hJ
    (convex_ball (0:ℂ) (centralRadius f)).isPreconnected (Metric.mem_ball_self hρ) (closure_mono hsub hc)
  have hh := hid (by simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hC :
    conj C ∈ Metric.ball (0:ℂ) (centralRadius f))
  simpa only [H, Complex.conj_conj] using hh

lemma centralW_analytic (f : Flux) (C : ℂ) (a : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) : AnalyticAt ℂ (fun z => centralW f z a) C := by
  -- Proposition 8.1, Step 3: the exact multiplier is holomorphic in C.
  have hr : AnalyticAt ℂ (fun z => centralR f z a) C := by unfold centralR; fun_prop
  have hδ := central_delta_analytic f C a hC
  have hp : 1+centralDelta f C a ≠ 0 := by
    intro hh
    have ht := central_delta_plus f C a
    rw [hh,norm_zero] at ht
    linarith
  exact hr.div (analyticAt_const.mul (analyticAt_const.add hδ))
    (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) Complex.I_ne_zero) hp)

lemma centralW_hasDerivAt_zero (f : Flux) (a : ℝ) :
    HasDerivAt (fun z : ℂ => centralW f z a) (-Complex.I*kappa f a/f.q) 0 := by
  -- Proposition 8.1, Step 3: w_C(0)=−iκ/q, since Δ(0)=1.
  have hδ := central_delta_analytic f 0 a (by simpa only [norm_zero] using (central_radius_bounds f).1.le)
  have he : (fun z : ℂ => centralR f z a) = (fun z => (4*kappa f a/f.q)*z) := by
    funext z
    dsimp [centralR]
    ring
  have hr : HasDerivAt (fun z : ℂ => centralR f z a) (4*kappa f a/f.q) 0 := by
    rw [he]
    simpa only [id_eq,mul_one] using! (hasDerivAt_id (0:ℂ)).const_mul (4*kappa f a/f.q)
  have hd := (hδ.differentiableAt.hasDerivAt.const_add 1).const_mul (2*Complex.I)
  have hh := hr.div hd (by simp [centralDelta, centralR])
  have hq : (f.q:ℂ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  convert hh using 1
  · rfl
  · simp [centralDelta, centralR] <;> field_simp [hq] <;>
      ring_nf <;> simp [Complex.I_sq, pow_succ] <;> ring

lemma central_inverse_deriv_zero (f : Flux) (ε : ℝ) (hε : 0 < ε)
    (C : ℂ → ℝ → ℂ) (h0 : ∀ a, C 0 a = 0)
    (ha : ∀ a, AnalyticAt ℂ (C · a) 0)
    (he : ∀ x a, ‖x‖ < ε → x = C x a*centralJ f (C x a) a) (a : ℝ) :
    deriv (C · a) 0 = 1 := by
  -- Proposition 8.1, Step 3: differentiate x=CJ at the normalized zero section.
  have hc := (ha a).differentiableAt.hasDerivAt
  have hj : HasDerivAt (fun z : ℂ => centralJ f z a)
      (deriv (fun z => centralJ f z a) 0) (C 0 a) := by
    rw [h0]
    exact (centralJ_analytic f 0 a
      (by simpa only [norm_zero] using (central_radius_bounds f).1.le)).differentiableAt.hasDerivAt
  have hh := hc.mul (hj.comp 0 hc)
  have hp : HasDerivAt (fun x : ℂ => C x a*centralJ f (C x a) a) (deriv (C · a) 0) 0 := by
    simpa only [Pi.mul_apply,Function.comp_apply,h0,centralJ_zero,mul_one,zero_mul,add_zero] using! hh
  have heq : (fun x : ℂ => x) =ᶠ[𝓝 (0:ℂ)] (fun x => C x a*centralJ f (C x a) a) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hε] with x hx
    exact he x a (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  exact (hp.congr_of_eventuallyEq heq).unique (hasDerivAt_id 0)

lemma central_inverse_real (f : Flux) (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r)
    (hrρ : r ≤ centralRadius f) (C : ℂ → ℝ → ℂ)
    (h0 : ∀ a, C 0 a = 0)
    (hb : ∀ x a, ‖x‖ < ε → ‖C x a‖ < r ∧ x = C x a*centralJ f (C x a) a)
    (ha : ∀ a, AnalyticOnNhd ℂ (C · a) (Metric.ball 0 ε)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ x : ℝ, |x| < η → ∀ a : ℝ, (C x a).im = 0 := by
  -- Proposition 8.1, Step 3: real coefficients and uniqueness of the
  -- small inverse imply a real inverse on real levels, uniformly in angle.
  obtain ⟨r₀,hr₀,hu⟩ := central_uniform_root_unique f
  let K : ℝ := 4*r/ε
  have hK : 0 < K := by dsimp [K]; positivity
  let η : ℝ := min (ε/2) (min r₀ (r₀/(K+1)))
  have hη : 0 < η := lt_min (by positivity) (lt_min hr₀ (by positivity))
  have hηε : η ≤ ε := (min_le_left _ _).trans (by linarith)
  refine ⟨η,hη,hηε,fun x hx a => ?_⟩
  have hxε : ‖(x:ℂ)‖ < ε := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hx.trans_le hηε
  obtain ⟨hcx,hxe⟩ := hb x a hxε
  have hbound := analytic_increment_bound (C · a) ε r hε (ha a)
    (fun z hz => (hb z a (by simpa only [Metric.mem_ball, dist_zero_right] using hz)).1.le)
    (x:ℂ) (by
      have hh := hx.trans_le (min_le_left (ε/2) (min r₀ (r₀/(K+1))))
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hh.le)
  rw [h0, sub_zero] at hbound
  have hsmall : ‖C x a‖ < r₀ := by
    have hh : |x| < r₀/(K+1) := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hh' := (lt_div_iff₀ (by positivity : 0 < K+1)).mp hh
    have hn : ‖C x a‖ ≤ K*|x| := by
      simpa only [K,Complex.norm_real,Real.norm_eq_abs] using hbound
    nlinarith [abs_nonneg x]
  have hJ := centralJ_conj_complex f (C x a) a (hcx.trans_le hrρ)
  have hconjroot : conj (C x a)*centralJ f (conj (C x a)) a = (x:ℂ) := by
    have hh := congrArg conj hxe
    simp only [Complex.conj_ofReal, map_mul, hJ] at hh
    exact hh.symm
  have hx₀ : ‖(x:ℂ)‖ < r₀ := by
    have hh := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hh
  have he := hu a x (conj (C x a)) (C x a) hx₀
    (by simpa only [Complex.norm_conj] using hsmall) hsmall hconjroot hxe.symm
  have him := congrArg Complex.im he
  simp only [Complex.conj_im] at him
  linarith


section InverseJetEstimates
open Metric

-- Proposition 8.1 Step 3: Cauchy's estimate makes the first jet uniform.
lemma central_inverse_quadratic (f : Flux) (ε r : ℝ) (hε : 0 < ε)
    (C : ℂ → ℝ → ℂ) (h0 : ∀ a, C 0 a = 0)
    (ha : ∀ a, AnalyticOnNhd ℂ (C · a) (ball 0 ε))
    (hb : ∀ z a, ‖z‖ < ε → ‖C z a‖ ≤ r)
    (hd : ∀ a, deriv (C · a) 0 = 1) (x : ℂ) (hx : ‖x‖ ≤ ε/4) (a : ℝ) :
    ‖C x a-x‖ ≤ (32*(r+ε)/ε^2)*‖x‖^2 := by
  let G : ℂ → ℂ := fun z => C z a-z
  have hG : AnalyticOnNhd ℂ G (ball 0 ε) := fun z hz => (ha a z hz).sub analyticAt_id
  have hB (z : ℂ) (hz : z ∈ ball (0:ℂ) ε) : ‖G z‖ ≤ r+ε := by
    have hn : ‖z‖ < ε := by simpa only [mem_ball, dist_zero_right] using hz
    exact (norm_sub_le _ _).trans (add_le_add (hb z a hn) hn.le)
  have hD : deriv G 0 = 0 := by
    have hh := ((ha a 0 (mem_ball_self hε)).differentiableAt.hasDerivAt).sub (hasDerivAt_id (0:ℂ))
    simpa only [G, hd, sub_self,Pi.sub_apply,id_eq] using! hh.deriv
  exact analytic_quadratic_zero G ε (r+ε) hε hG hB
    (by simp only [G,h0,sub_self]) hD x hx

lemma central_inverse_multiplier_quadratic (f : Flux) (ε r : ℝ) (hε : 0 < ε)
    (hrρ : r ≤ centralRadius f) (C : ℂ → ℝ → ℂ) (h0 : ∀ a, C 0 a = 0)
    (ha : ∀ a, AnalyticOnNhd ℂ (C · a) (ball 0 ε))
    (hb : ∀ z a, ‖z‖ < ε → ‖C z a‖ ≤ r)
    (hd : ∀ a, deriv (C · a) 0 = 1) (x : ℂ) (hx : ‖x‖ ≤ ε/4) (a : ℝ) :
    ‖centralW f (C x a) a-(-Complex.I*kappa f a/f.q)*x‖ ≤
      (32*(1+ε)/ε^2)*‖x‖^2 := by
  let s : ℂ := -Complex.I*kappa f a/f.q
  let G : ℂ → ℂ := fun z => centralW f (C z a) a-s*z
  have hG : AnalyticOnNhd ℂ G (ball 0 ε) := by
    intro z hz
    have hn : ‖z‖ < ε := by simpa only [mem_ball,dist_zero_right] using hz
    exact ((centralW_analytic f (C z a) a ((hb z a hn).trans hrρ)).comp
      (f := fun w : ℂ => C w a) (ha a z hz)).sub
      (analyticAt_const.mul analyticAt_id)
  have hs : ‖s‖ ≤ 1 := by
    have hq : (1:ℝ) ≤ f.q := by exact_mod_cast f.q_pos
    dsimp [s]
    simp only [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_natCast]
    exact (div_le_one (by linarith : (0:ℝ) < f.q)).mpr ((central_kappa_bound f a).trans (by linarith))
  have hB (z : ℂ) (hz : z ∈ ball (0:ℂ) ε) : ‖G z‖ ≤ 1+ε := by
    have hn : ‖z‖ < ε := by simpa only [mem_ball,dist_zero_right] using hz
    have hw := central_scalar_bounds f (C z a) a ((hb z a hn).trans hrρ)
    have hsz : ‖s*z‖ ≤ ε := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hs (norm_nonneg z)).trans (by simpa only [one_mul] using hn.le)
    exact (norm_sub_le _ _).trans (add_le_add (hw.1.trans (by linarith [hw.2.1])) hsz)
  have hD : deriv G 0 = 0 := by
    have hc := (ha a 0 (mem_ball_self hε)).differentiableAt.hasDerivAt
    have hw := (centralW_hasDerivAt_zero f a).comp_of_eq 0 hc (h0 a).symm
    have hh := hw.sub ((hasDerivAt_id (0:ℂ)).const_mul s)
    simpa only [G,hd,mul_one,sub_self,s,Pi.sub_apply,Pi.mul_apply,Function.comp_apply,id_eq] using! hh.deriv
  exact analytic_quadratic_zero G ε (1+ε) hε hG hB
    (by simp [G,h0,centralW,centralR]) hD x hx

-- The third jet is the elapsed-time Jacobian in the frozen system.
lemma central_inverse_time_increment (f : Flux) (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r)
    (hrρ : r ≤ centralRadius f) (C : ℂ → ℝ → ℂ) (h0 : ∀ a, C 0 a = 0)
    (ha : ∀ a, AnalyticOnNhd ℂ (C · a) (ball 0 ε))
    (hb : ∀ z a, ‖z‖ < ε → ‖C z a‖ ≤ r)
    (hd : ∀ a, deriv (C · a) 0 = 1) (x : ℂ) (hx : ‖x‖ ≤ ε/4) (a : ℝ) :
    ‖deriv (C · a) x/centralDelta f (C x a) a-1‖ ≤
      (128*r/(3*ε^2))*‖x‖ := by
  let H : ℂ → ℂ := fun z => deriv (C · a) z/centralDelta f (C z a) a
  have hH : AnalyticOnNhd ℂ H (ball 0 (ε/2)) := by
    intro z hz
    have hn : ‖z‖ < ε := by
      have hh : ‖z‖ < ε/2 := by simpa only [mem_ball,dist_zero_right] using hz
      linarith
    have hc := ha a z (by simpa only [mem_ball,dist_zero_right] using hn)
    have hδ := (central_delta_analytic f (C z a) a ((hb z a hn).trans hrρ)).comp
      (f := fun w : ℂ => C w a) hc
    have hnδ := (central_scalar_bounds f (C z a) a ((hb z a hn).trans hrρ)).2.2.1
    have hne : centralDelta f (C z a) a ≠ 0 := by
      intro he
      rw [he,norm_zero] at hnδ
      linarith
    exact hc.deriv.div hδ hne
  have hB (z : ℂ) (hz : z ∈ ball (0:ℂ) (ε/2)) : ‖H z‖ ≤ 16*r/(3*ε) := by
    have hn : ‖z‖ < ε/2 := by simpa only [mem_ball,dist_zero_right] using hz
    have hn' : ‖z‖ < ε := by linarith
    have hdB := analytic_deriv_bound_half (C · a) ε r hε (ha a)
      (fun w hw => hb w a (by simpa only [mem_ball,dist_zero_right] using hw)) z hn.le
    have hδB := (central_scalar_bounds f (C z a) a ((hb z a hn').trans hrρ)).2.2.1
    change ‖deriv (C · a) z/centralDelta f (C z a) a‖ ≤ _
    rw [norm_div]
    calc
      _ ≤ (4*r/ε)/(3/4) := div_le_div₀ (by positivity) hdB (by norm_num) hδB
      _ = _ := by field_simp <;> ring
  have hH0 : H 0 = 1 := by simp [H,h0,hd,centralDelta,centralR]
  have hh := analytic_increment_bound H (ε/2) (16*r/(3*ε)) (by positivity) hH hB x
    (by linarith)
  rw [hH0] at hh
  have he : 4*(16*r/(3*ε))/(ε/2) = 128*r/(3*ε^2) := by field_simp <;> ring
  rwa [he] at hh



lemma central_inverse_local_extension (f : Flux) (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r)
    (C : ℂ → ℝ → ℂ) (h0 : ∀ a, C 0 a = 0)
    (ha : ∀ a, AnalyticOnNhd ℂ (C · a) (ball 0 ε))
    (hb : ∀ z a, ‖z‖ < ε → ‖C z a‖ ≤ r ∧ z = C z a*centralJ f (C z a) a) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ x : ℂ, ‖x‖ < η → ∀ a : ℝ,
      ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (x,(a:ℂ)) ∧
        (fun p : ℂ × ℝ => C p.1 p.2) =ᶠ[𝓝 (x,a)] (fun p => G (p.1,(p.2:ℂ))) := by
  -- Proposition 8.1 Step 3: uniqueness glues the jointly holomorphic local
  -- branches. These witnesses also control all level derivatives under the
  -- compact angular integral of Proposition 8.2 Step 1.
  obtain ⟨r₀,hr₀,hu⟩ := central_uniform_root_unique f
  obtain ⟨εB,hεB,hB⟩ := central_uniform_branches f r₀ hr₀
  let K : ℝ := 4*r/ε
  have hK : 0 < K := by dsimp [K]; positivity
  let η : ℝ := min (ε/2) (min εB (min r₀ (r₀/(K+1))))
  have hη : 0 < η := lt_min (by positivity) (lt_min hεB (lt_min hr₀ (by positivity)))
  have hηε : η ≤ ε := (min_le_left _ _).trans (by linarith)
  have hηB : η ≤ εB := (min_le_right _ _).trans (min_le_left _ _)
  have hηr : η ≤ r₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηK : η ≤ r₀/(K+1) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall (x : ℂ) (a : ℝ) (hx : ‖x‖ < η) : ‖C x a‖ < r₀ := by
    have hh := analytic_increment_bound (C · a) ε r hε (ha a)
      (fun z hz => (hb z a (by simpa only [mem_ball,dist_zero_right] using hz)).1) x
      ((hx.trans_le (min_le_left _ _)).le)
    rw [h0,sub_zero] at hh
    have hn : ‖C x a‖ ≤ K*‖x‖ := hh
    have hxK := (lt_div_iff₀ (by positivity : 0 < K+1)).mp (hx.trans_le hηK)
    nlinarith [norm_nonneg x]
  refine ⟨η,hη,hηε,fun x hx a => ?_⟩
  obtain ⟨G,hG,_,hGe⟩ := hB a x (hx.trans_le hηB)
  refine ⟨G,hG,?_⟩
  have hn : ∀ᶠ p : ℂ × ℝ in 𝓝 (x,a), ‖p.1‖ < η :=
    continuousAt_fst.norm.eventually_lt_const hx
  filter_upwards [hn,hGe] with p hp hq
  exact hu p.2 p.1 _ _ (hp.trans_le hηr) (hsmall p.1 p.2 hp) hq.1
    (hb p.1 p.2 (hp.trans_le hηε)).2.symm hq.2.symm



lemma central_inverse_with_jets (f : Flux) :
    ∃ ε A : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < A ∧ ∃ C : ℂ → ℝ → ℂ,
      (∀ x, Function.Periodic (C x) (2*Real.pi)) ∧
      (∀ a, AnalyticOnNhd ℂ (C · a) (ball 0 ε)) ∧
      (∀ p : ℝ × ℝ, |p.1| < ε → AnalyticAt ℝ (fun b : ℝ × ℝ => C b.1 b.2) p) ∧
      (∀ a, C 0 a = 0) ∧
      (∀ x a, ‖x‖ < ε → ‖C x a‖ < centralRadius f ∧
        x = C x a*centralJ f (C x a) a ∧
        ‖C x a-x‖ ≤ A*‖x‖^2 ∧
        ‖centralW f (C x a) a-(-Complex.I*kappa f a/f.q)*x‖ ≤ A*‖x‖^2 ∧
        ‖deriv (C · a) x/centralDelta f (C x a) a-1‖ ≤ A*‖x‖) ∧
      (∀ x : ℝ, |x| < ε → ∀ a : ℝ, (C x a).im = 0) ∧
      (∀ x : ℝ, |x| < ε → ∀ a : ℝ,
        0 < (deriv (C · a) x/centralDelta f (C x a) a).re) ∧
      (∀ x : ℂ, ‖x‖ < ε → ∀ a : ℝ, ∃ G : ℂ × ℂ → ℂ,
        AnalyticAt ℂ G (x,(a:ℂ)) ∧
        (fun p : ℂ × ℝ => C p.1 p.2) =ᶠ[𝓝 (x,a)] (fun p => G (p.1,(p.2:ℂ)))) := by
  -- Proposition 8.1 Step 3: choose one common smaller disk for the
  -- normalized inverse, all three jets, reality and positive elapsed time.
  obtain ⟨R,r,hR,hr,hrρ,C,hper,h0,hb,ha,haR⟩ := central_inverse_family f
  have hd (a : ℝ) : deriv (C · a) 0 = 1 :=
    central_inverse_deriv_zero f R hR C h0 (fun a => ha a 0 (mem_ball_self hR))
      (fun z a hz => (hb z a hz).2) a
  obtain ⟨η,hη,hηR,hreal⟩ := central_inverse_real f R r hR hr hrρ C h0 hb ha
  obtain ⟨θ,hθ,hθR,hext⟩ := central_inverse_local_extension f R r hR hr C h0 ha
    (fun z a hz => ⟨(hb z a hz).1.le,(hb z a hz).2⟩)
  let K₁ : ℝ := 32*(r+R)/R^2
  let K₂ : ℝ := 32*(1+R)/R^2
  let K₃ : ℝ := 128*r/(3*R^2)
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
  let A : ℝ := 1+K₁+K₂+K₃
  have hA : 0 < A := by dsimp [A]; linarith
  have hKA : K₁ ≤ A ∧ K₂ ≤ A ∧ K₃ ≤ A := by dsimp [A]; constructor <;> (try constructor) <;> linarith
  let ε : ℝ := min 1 (min (R/4) (min η (min θ (1/(2*A)))))
  have hε : 0 < ε := lt_min one_pos (lt_min (by positivity)
    (lt_min hη (lt_min hθ (by positivity))))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεR4 : ε ≤ R/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεθ : ε ≤ θ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hεA : ε ≤ 1/(2*A) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hεR : ε ≤ R := hεR4.trans (by linarith)
  have hj (z : ℂ) (a : ℝ) (hz : ‖z‖ < ε) :
      ‖C z a‖ < centralRadius f ∧ z = C z a*centralJ f (C z a) a ∧
      ‖C z a-z‖ ≤ A*‖z‖^2 ∧
      ‖centralW f (C z a) a-(-Complex.I*kappa f a/f.q)*z‖ ≤ A*‖z‖^2 ∧
      ‖deriv (C · a) z/centralDelta f (C z a) a-1‖ ≤ A*‖z‖ := by
    have hzR := hz.trans_le hεR
    have hz4 := (hz.trans_le hεR4).le
    have hbound : ∀ w a, ‖w‖ < R → ‖C w a‖ ≤ r := fun w a hw => (hb w a hw).1.le
    refine ⟨(hb z a hzR).1.trans_le hrρ,(hb z a hzR).2,?_,?_,?_⟩
    · exact (central_inverse_quadratic f R r hR C h0 ha hbound hd z hz4 a).trans
        (mul_le_mul_of_nonneg_right hKA.1 (sq_nonneg _))
    · exact (central_inverse_multiplier_quadratic f R r hR hrρ C h0 ha hbound hd z hz4 a).trans
        (mul_le_mul_of_nonneg_right hKA.2.1 (sq_nonneg _))
    · exact (central_inverse_time_increment f R r hR hr hrρ C h0 ha hbound hd z hz4 a).trans
        (mul_le_mul_of_nonneg_right hKA.2.2 (norm_nonneg _))
  refine ⟨ε,A,hε,hε1,hA,C,hper,?_,?_,h0,hj,?_,?_,?_⟩
  · intro a
    exact (ha a).mono (Metric.ball_subset_ball hεR)
  · intro p hp
    exact haR p (hp.trans_le hεR)
  · intro x hx a
    exact hreal x (hx.trans_le hεη) a
  · intro x hx a
    have hn : ‖(x:ℂ)‖ < ε := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx
    have hh := (hj x a hn).2.2.2.2
    have hs : A*‖(x:ℂ)‖ < 1/2 := by
      have ht := (lt_div_iff₀ (by positivity : 0 < 2*A)).mp (hn.trans_le hεA)
      nlinarith
    have hre := Complex.re_le_norm (1-deriv (C · a) x/centralDelta f (C x a) a)
    rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at hre
    linarith
  · intro x hx a
    exact hext x (hx.trans_le hεθ) a


end InverseJetEstimates

section GraphOrbitTools
open Metric


lemma central_small_root_agreement (f : Flux) (R S A B : ℝ)
    (hR : 0 < R) (hS : 0 < S) (hA : 0 < A) (hB : 0 < B)
    (C D : ℂ → ℝ → ℂ)
    (hC : ∀ z a, ‖z‖ < R → z = C z a*centralJ f (C z a) a ∧ ‖C z a-z‖ ≤ A*‖z‖^2)
    (hD : ∀ z a, ‖z‖ < S → z = D z a*centralJ f (D z a) a ∧ ‖D z a-z‖ ≤ B*‖z‖^2) :
    ∃ η : ℝ, 0 < η ∧ η ≤ R ∧ η ≤ S ∧ ∀ z : ℂ, ‖z‖ < η → ∀ a : ℝ, C z a = D z a := by
  -- Proposition 8.1 Step 3: all normalized small inverse graphs coincide
  -- by the same uniform local uniqueness used to glue the graph.
  obtain ⟨r₀,hr₀,hu⟩ := central_uniform_root_unique f
  let K : ℝ := A+B+3
  have hK : 0 < K := by dsimp [K]; linarith
  let η : ℝ := min R (min S (min 1 (min r₀ (r₀/K))))
  have hη : 0 < η := lt_min hR (lt_min hS (lt_min one_pos (lt_min hr₀ (by positivity))))
  have hηR : η ≤ R := min_le_left _ _
  have hηS : η ≤ S := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηr : η ≤ r₀ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hηK : η ≤ r₀/K := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨η,hη,hηR,hηS,fun z hz a => ?_⟩
  have hn : ‖z‖ < 1 := hz.trans_le hη1
  have hsq : ‖z‖^2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
  have hzK := (lt_div_iff₀ hK).mp (hz.trans_le hηK)
  have hcb := hC z a (hz.trans_le hηR)
  have hdb := hD z a (hz.trans_le hηS)
  have hsmall (E : ℂ) (V : ℝ) (hV : 0 ≤ V) (hVK : V+1 ≤ K)
      (hE : ‖E-z‖ ≤ V*‖z‖^2) : ‖E‖ < r₀ := by
    have hnorm : ‖E‖ ≤ ‖E-z‖+‖z‖ := by
      calc
        ‖E‖ = ‖(E-z)+z‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hh := mul_le_mul_of_nonneg_left hsq hV
    have ht := mul_le_mul_of_nonneg_right hVK (norm_nonneg z)
    nlinarith
  exact hu a z _ _ (hz.trans_le hηr)
    (hsmall (C z a) A hA.le (by dsimp [K]; linarith) hcb.2)
    (hsmall (D z a) B hB.le (by dsimp [K]; linarith) hdb.2) hcb.1.symm hdb.1.symm

def complexCentralW (f : Flux) (p : ℂ × ℂ) : ℂ :=
  complexCentralR f p/(2*Complex.I*(1+complexCentralDelta f p))

lemma complexCentralR_real (f : Flux) (C : ℂ) (a : ℝ) :
    complexCentralR f (C,(a:ℂ)) = centralR f C a := by
  simp only [complexCentralR,centralR,complexKappa_real]

lemma complexCentralDelta_real (f : Flux) (C : ℂ) (a : ℝ) :
    complexCentralDelta f (C,(a:ℂ)) = centralDelta f C a := by
  simp only [complexCentralDelta,centralDelta,complexCentralR_real]

lemma complexCentralW_real (f : Flux) (C : ℂ) (a : ℝ) :
    complexCentralW f (C,(a:ℂ)) = centralW f C a := by
  simp only [complexCentralW,centralW,complexCentralR_real,complexCentralDelta_real]

lemma complex_central_w_regular (f : Flux) (C : ℂ) (a : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) : AnalyticAt ℂ (complexCentralW f) (C,(a:ℂ)) := by
  have hr : AnalyticAt ℂ (complexCentralR f) (C,(a:ℂ)) :=
    ((analyticAt_const.mul (complex_kappa_analytic f (C,a))).mul analyticAt_fst).div_const
  have hδ := complex_central_delta_regular f C a hC
  apply hr.div (analyticAt_const.mul (analyticAt_const.add hδ))
  simp only [Pi.mul_apply,Pi.add_apply]
  rw [complexCentralDelta_real]
  apply mul_ne_zero (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) Complex.I_ne_zero)
  intro he
  have hh := central_delta_plus f C a
  rw [he,norm_zero] at hh
  linarith

def centralMomentDensity (f : Flux) (C : ℂ → ℝ → ℂ) (m : ℕ) (p : ℂ × ℝ) : ℂ :=
  centralW f (C p.1 p.2) p.2^m *
    (deriv (C · p.2) p.1/centralDelta f (C p.1 p.2) p.2)

lemma central_moment_local_extension (f : Flux) (C : ℂ → ℝ → ℂ) (m : ℕ) (p : ℂ × ℝ)
    (hC : ‖C p.1 p.2‖ ≤ centralRadius f)
    (hloc : ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧
      (fun q : ℂ × ℝ => C q.1 q.2) =ᶠ[𝓝 p] (fun q => G (q.1,(q.2:ℂ)))) :
    ∃ H : ℂ × ℂ → ℂ, AnalyticAt ℂ H (p.1,(p.2:ℂ)) ∧
      centralMomentDensity f C m =ᶠ[𝓝 p] (fun q => H (q.1,(q.2:ℂ))) := by
  -- Proposition 8.2 Step 1: the angular moment density is locally
  -- jointly holomorphic in level and complexified incident angle.
  obtain ⟨G,hG,he⟩ := hloc
  have hGval : G (p.1,(p.2:ℂ)) = C p.1 p.2 := he.self_of_nhds.symm
  have hm : AnalyticAt ℂ (fun q : ℂ × ℂ => (G q,q.2)) (p.1,(p.2:ℂ)) :=
    hG.prod analyticAt_snd
  have hw := (complex_central_w_regular f (C p.1 p.2) p.2 hC).comp_of_eq hm (by rw [hGval])
  have hδ := (complex_central_delta_regular f (C p.1 p.2) p.2 hC).comp_of_eq hm (by rw [hGval])
  have hδne : complexCentralDelta f (G (p.1,(p.2:ℂ)),(p.2:ℂ)) ≠ 0 := by
    rw [hGval,complexCentralDelta_real]
    intro hh
    have ht := (central_scalar_bounds f (C p.1 p.2) p.2 hC).2.2.1
    rw [hh,norm_zero] at ht
    linarith
  let H : ℂ × ℂ → ℂ := fun q => complexCentralW f (G q,q.2)^m *
    (jointLevelJet G 1 q/complexCentralDelta f (G q,q.2))
  have hH : AnalyticAt ℂ H (p.1,(p.2:ℂ)) :=
    (hw.pow m).mul ((jointLevelJet_analytic G _ hG 1).div hδ hδne)
  have hd := (mixedLevelJet_congr _ _ p he 1).trans (mixedLevelJet_joint G p hG 1)
  refine ⟨H,hH,?_⟩
  filter_upwards [he,hd] with q hq hqd
  change deriv (C · q.2) q.1 = jointLevelJet G 1 (q.1,(q.2:ℂ)) at hqd
  dsimp only [centralMomentDensity,H]
  rw [← hqd,← hq,complexCentralW_real,complexCentralDelta_real]



lemma centralU_analytic (f : Flux) (C : ℂ) (a : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) : AnalyticAt ℂ (fun z => centralU f z a) C := by
  have hr : AnalyticAt ℂ (fun z => centralR f z a) C := by unfold centralR; fun_prop
  have hh : AnalyticAt ℂ (fun z => centralR f z a/2) C := hr.div_const
  exact hh.add (analyticAt_const.mul (central_delta_analytic f C a hC))

lemma centralU_hasDerivAt (f : Flux) (C : ℂ) (a : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) :
    HasDerivAt (fun z : ℂ => centralU f z a)
      (centralU f C a*(-2*Complex.I*kappa f a/(f.q*centralDelta f C a))) C := by
  -- Proposition 8.1 Step 2: d log u = dr/(2i Delta). Differentiate
  -- r=u+u^-1 and use u-u^-1=2i Delta on the regular branch.
  have hu := (centralU_inverse f C a).1
  have hδb := (central_scalar_bounds f C a hC).2.2.1
  have hδ : centralDelta f C a ≠ 0 := by intro he; rw [he,norm_zero] at hδb; linarith
  have hq : (f.q:ℂ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have hUa := centralU_analytic f C a hC
  let u := centralU f C a
  have hun : u ≠ 0 := hu
  let D := deriv (fun z => centralU f z a) C
  have hU : HasDerivAt (fun z => centralU f z a) D C := hUa.differentiableAt.hasDerivAt
  have hi : (fun z => centralU f z a+(centralU f z a)⁻¹) = fun z => centralR f z a := by
    funext z
    rw [(centralU_inverse f z a).2]
    dsimp only [centralU]
    ring
  have hr : HasDerivAt (fun z : ℂ => centralR f z a) (4*kappa f a/f.q) C := by
    have he : (fun z : ℂ => centralR f z a) = fun z => (4*kappa f a/f.q)*z := by
      funext z
      dsimp only [centralR]
      ring
    rw [he]
    simpa only [id_eq,mul_one] using! (hasDerivAt_id C).const_mul (4*kappa f a/f.q)
  have he : D-D/u^2 = 4*kappa f a/f.q := by
    have hh := hU.add (hU.inv hu)
    have hh' : HasDerivAt (fun z => centralU f z a+(centralU f z a)⁻¹) (D-D/u^2) C := by
      simpa only [Pi.add_apply,Pi.inv_apply,u,neg_div,← sub_eq_add_neg] using! hh
    rw [hi] at hh'
    exact hh'.unique hr
  have hinv : u⁻¹ = centralR f C a/2-Complex.I*centralDelta f C a := (centralU_inverse f C a).2
  have hd : u-u⁻¹ = 2*Complex.I*centralDelta f C a := by
    rw [hinv]
    dsimp only [u,centralU]
    ring
  have he' : D*(2*Complex.I*centralDelta f C a/u) = 4*kappa f a/f.q := by
    rw [← hd]
    change D*((u-u⁻¹)/u) = _
    calc
      _ = D-D/u^2 := by field_simp [hun] <;> ring
      _ = _ := he
  have hD : D = u*(-2*Complex.I*kappa f a/(f.q*centralDelta f C a)) := by
    have hn : 2*Complex.I*centralDelta f C a/u ≠ 0 := by
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hδ) hu
    apply mul_right_cancel₀ hn
    change D*(2*Complex.I*centralDelta f C a/u) =
      (u*(-2*Complex.I*kappa f a/(f.q*centralDelta f C a)))*(2*Complex.I*centralDelta f C a/u)
    rw [he']
    field_simp [hun,hδ,hq,Complex.I_ne_zero] <;> ring_nf <;> simp [Complex.I_sq]
  rw [hD] at hU
  exact hU


lemma centralZ_hasDerivAt (f : Flux) (a : ℝ) (hk : kappa f a ≠ 0) :
    HasDerivAt (inputZ f) (inputZ f a/(2*kappa f a)) a := by
  -- Proposition 8.1 Step 1: d alpha = 2 kappa d log z, on either
  -- parity chart away from a one-channel angle.
  by_cases ho : Odd f.q
  · have hs : Real.sin a ≠ 0 := by
      intro he
      apply hk
      simp [kappa,ho,he]
    have hsh : Real.sin (a/2) ≠ 0 := by
      intro he
      apply hs
      rw [show a = a/2+a/2 by ring,Real.sin_add,he]
      ring
    have hch : Real.cos (a/2) ≠ 0 := by
      intro he
      apply hs
      rw [show a = a/2+a/2 by ring,Real.sin_add,he]
      ring
    have ha : HasDerivAt (fun t : ℝ => t/2) (1/2) a := (hasDerivAt_id a).div_const 2
    have hsin := (Real.hasDerivAt_sin (a/2)).comp a ha
    have hcos := (Real.hasDerivAt_cos (a/2)).comp a ha
    have hh := ((hsin.div hcos hch).ofReal_comp).const_mul (zOdd f)
    have hsa : (Real.sin a:ℂ) = 2*(Real.sin (a/2):ℂ)*(Real.cos (a/2):ℂ) := by
      have he : Real.sin a = 2*Real.sin (a/2)*Real.cos (a/2) := by
        calc
          Real.sin a = Real.sin (2*(a/2)) := by congr 1 <;> ring
          _ = _ := Real.sin_two_mul (a/2)
      exact_mod_cast he
    have ht : (Real.cos (a/2):ℂ)^2+(Real.sin (a/2):ℂ)^2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (a/2)
    convert hh using 1
    · funext t
      simp only [inputZ,if_pos ho,Function.comp_apply,Pi.div_apply]
    · simp only [inputZ,kappa,if_pos ho,Complex.ofReal_div,Complex.ofReal_sub,
        Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_pow,
        Function.comp_apply,Pi.div_apply,Complex.ofReal_one]
      rw [hsa]
      have hsc : (Real.sin (a/2):ℂ) ≠ 0 := by exact_mod_cast hsh
      have hcc : (Real.cos (a/2):ℂ) ≠ 0 := by exact_mod_cast hch
      field_simp [hsc,hcc] <;> linear_combination -(zOdd f)*ht
  · have hb : beta f ≠ 0 := by simp [beta,Complex.I_ne_zero]
    have hh := (((hasDerivAt_id a).ofReal_comp).const_mul (beta f)).cexp
    convert hh using 1
    · funext t
      simp only [inputZ,if_neg ho,id_eq]
    · simp only [inputZ,kappa,if_neg ho,id_eq,Complex.ofReal_one,mul_one]
      field_simp [hb] <;> ring


def complexCentralU (f : Flux) (p : ℂ × ℂ) : ℂ :=
  complexCentralR f p/2+Complex.I*complexCentralDelta f p

lemma complexCentralU_real (f : Flux) (C : ℂ) (a : ℝ) :
    complexCentralU f (C,(a:ℂ)) = centralU f C a := by
  simp only [complexCentralU,centralU,complexCentralR_real,complexCentralDelta_real]

lemma complex_central_u_regular (f : Flux) (C : ℂ) (a : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) : AnalyticAt ℂ (complexCentralU f) (C,(a:ℂ)) := by
  have hr : AnalyticAt ℂ (complexCentralR f) (C,(a:ℂ)) :=
    ((analyticAt_const.mul (complex_kappa_analytic f (C,a))).mul analyticAt_fst).div_const
  have hh : AnalyticAt ℂ (fun p => complexCentralR f p/2) (C,(a:ℂ)) := hr.div_const
  exact hh.add (analyticAt_const.mul (complex_central_delta_regular f C a hC))

lemma central_curve_u_analytic (f : Flux) (C : ℂ → ℝ → ℂ) (x : ℂ) (a : ℝ)
    (hb : ‖C x a‖ ≤ centralRadius f)
    (hloc : ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (x,(a:ℂ)) ∧
      (fun p : ℂ × ℝ => C p.1 p.2) =ᶠ[𝓝 (x,a)] (fun p => G (p.1,(p.2:ℂ)))) :
    AnalyticAt ℝ (fun b : ℝ => centralU f (C x b) b) a := by
  obtain ⟨G,hG,he⟩ := mixed_comp_C_extension (complexCentralU f) C (x,a)
    (complex_central_u_regular f (C x a) a hb) hloc
  have he' : (fun p : ℂ × ℝ => centralU f (C p.1 p.2) p.2) =ᶠ[𝓝 (x,a)]
      (fun p => G (p.1,(p.2:ℂ))) := by
    filter_upwards [he] with p hp
    simpa only [complexCentralU_real] using hp
  obtain ⟨K,hK,_,hKe⟩ := mixed_angle_extension _ x a ⟨G,hG,he'⟩
  have hKR : AnalyticAt ℝ (fun b : ℝ => K b) a :=
    hK.restrictScalars.comp_of_eq (Complex.ofRealCLM.analyticAt a) rfl
  exact hKR.congr hKe

lemma central_real_curve_velocity (f : Flux) (R : ℝ) (C : ℂ → ℝ → ℂ)
    (ha : ∀ a, AnalyticOnNhd ℂ (C · a) (ball 0 R))
    (hb : ∀ z a, ‖z‖ < R → ‖C z a‖ ≤ centralRadius f ∧ z = C z a*centralJ f (C z a) a)
    (hloc : ∀ p : ℂ × ℝ, ‖p.1‖ < R → ∃ G : ℂ × ℂ → ℂ,
      AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧ (fun q : ℂ × ℝ => C q.1 q.2) =ᶠ[𝓝 p]
        (fun q => G (q.1,(q.2:ℂ))))
    (x a : ℝ) (hx : |x| < R) (hk : kappa f a ≠ 0) :
    HasDerivAt (fun b : ℝ => centralU f (C x b) b)
      ((deriv (C · a) x/centralDelta f (C x a) a)*
        (flowVelocity f (centralU f (C x a) a,inputZ f a)).1) a ∧
    HasDerivAt (inputZ f)
      ((deriv (C · a) x/centralDelta f (C x a) a)*
        (flowVelocity f (centralU f (C x a) a,inputZ f a)).2) a := by
  -- Proposition 8.1 Step 2: differentiate the level equation in x and
  -- along alpha; its area identity then gives the elapsed-time velocity.
  let u : ℝ → ℂ := fun b => centralU f (C x b) b
  let Z : ℝ → ℂ := inputZ f
  let Ua : ℂ := deriv u a
  let Du : ℂ := deriv (fun v => D f v (Z a)) (u a)
  let Dz : ℂ := deriv (D f (u a)) (Z a)
  let Cx : ℂ := deriv (C · a) x
  have hxn : ‖(x:ℂ)‖ < R := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx
  have hUa : HasDerivAt u Ua a :=
    (central_curve_u_analytic f C x a (hb x a hxn).1 (hloc (x,a) hxn)).differentiableAt.hasDerivAt
  have hZa := centralZ_hasDerivAt f a hk
  have hu : u a ≠ 0 := (centralU_inverse f (C x a) a).1
  have hz : Z a ≠ 0 := (incidentQ_regular f a hk).1
  have hDiff := StopProofs.D_joint_differentiable f (u a) (Z a) hu hz
  have hκc : Continuous (kappa f) := by
    by_cases ho : Odd f.q
    · have he : kappa f = fun b : ℝ => ((Real.sin b/2:ℝ):ℂ) := by funext b; simp only [kappa,if_pos ho]
      rw [he]
      fun_prop
    · have he : kappa f = fun _ : ℝ => (1/(2*beta f):ℂ) := by funext b; simp only [kappa,if_neg ho]
      rw [he]
      fun_prop
  have hlevelA : (fun b : ℝ => D f (u b) (Z b)) =ᶠ[𝓝 a] (fun _ => (4*x:ℂ)) := by
    filter_upwards [hκc.continuousAt.eventually_ne hk] with b hbκ
    dsimp only [u,Z]
    rw [central_level f (C x b) b hbκ,mul_assoc,← (hb x b hxn).2]
  have hAD := StopProofs.bivariate_chain_rule (fun p => D f p.1 p.2) u Z Ua (Z a/(2*kappa f a)) a
    hDiff hUa hZa
  have hα : Ua*Du+(Z a/(2*kappa f a))*Dz = 0 :=
    (hAD.congr_of_eventuallyEq hlevelA.symm).unique (hasDerivAt_const a (4*x:ℂ))
  have hCa := ha a x (by simpa only [mem_ball,dist_zero_right] using hxn)
  have hUX := (centralU_hasDerivAt f (C x a) a (hb x a hxn).1).comp (x:ℂ)
    hCa.differentiableAt.hasDerivAt
  have hDuDiff : DifferentiableAt ℂ (fun v => D f v (Z a)) (u a) := by
    have hm : DifferentiableAt ℂ (fun v : ℂ => (v,Z a)) (u a) :=
      differentiableAt_id.prodMk (differentiableAt_const (Z a))
    exact hDiff.comp (u a) (f := fun v : ℂ => (v,Z a)) hm
  have hlevelX : (fun z : ℂ => D f (centralU f (C z a) a) (Z a)) =ᶠ[𝓝 (x:ℂ)] (fun z => 4*z) := by
    filter_upwards [isOpen_ball.mem_nhds (by simpa only [mem_ball,dist_zero_right] using hxn : (x:ℂ) ∈ ball (0:ℂ) R)] with z hzR
    have hn : ‖z‖ < R := by simpa only [mem_ball,dist_zero_right] using hzR
    dsimp only [Z]
    rw [central_level f (C z a) a hk,mul_assoc,← (hb z a hn).2]
  have hfour : HasDerivAt (fun z : ℂ => 4*z) 4 (x:ℂ) := by
    simpa only [mul_one] using! (hasDerivAt_id (x:ℂ)).const_mul (4:ℂ)
  have hXraw := ((hDuDiff.hasDerivAt.comp (x:ℂ) hUX).congr_of_eventuallyEq hlevelX.symm).unique hfour
  have hX : (u a*(-2*Complex.I*kappa f a/(f.q*centralDelta f (C x a) a)))*Cx*Du = 4 := by
    change Du*((u a*(-2*Complex.I*kappa f a/(f.q*centralDelta f (C x a) a)))*Cx) = 4 at hXraw
    linear_combination hXraw
  have hDune : Du ≠ 0 := by intro he; rw [he,mul_zero] at hX; norm_num at hX
  have hδb := (central_scalar_bounds f (C x a) a (hb x a hxn).1).2.2.1
  have hδ : centralDelta f (C x a) a ≠ 0 := by intro he; rw [he,norm_zero] at hδb; linarith
  have hq : (f.q:ℂ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  obtain ⟨hvU,hvZ⟩ := coordinate_velocity_from_area f.q (kappa f a) (centralDelta f (C x a) a)
    (u a) (Z a) Cx Du Dz Ua hq hk hδ hDune hX hα
  rw [← hvU] at hUa
  rw [← hvZ] at hZa
  exact ⟨hUa,hZa⟩

lemma central_inverse_density_real (f : Flux) (R : ℝ) (C : ℂ → ℝ → ℂ)
    (ha : ∀ a, AnalyticOnNhd ℂ (C · a) (ball 0 R))
    (hr : ∀ x : ℝ, |x| < R → ∀ a : ℝ, (C x a).im = 0)
    (hb : ∀ z a, ‖z‖ < R → ‖C z a‖ ≤ centralRadius f)
    (x : ℝ) (hx : |x| < R) (a : ℝ) :
    (deriv (C · a) x/centralDelta f (C x a) a).im = 0 := by
  -- Proposition 8.1 Step 3: the elapsed-time differential is real on
  -- the fixed real graph, as are its level derivative and positive square root.
  have hxn : ‖(x:ℂ)‖ < R := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx
  have hCa := ha a x (by simpa only [mem_ball,dist_zero_right] using hxn)
  have hDi := holomorphic_real_deriv_im (C · a) x hCa (by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hx)] with y hy
    exact hr y (abs_lt.mpr hy) a)
  have hce : C x a = ((C x a).re:ℂ) := by
    apply Complex.ext <;> simp [hr x hx a]
  have hδc : conj (centralDelta f (C x a) a) = centralDelta f (C x a) a := by
    rw [hce]
    apply central_delta_conj_real
    rw [← hce]
    exact hb x a hxn
  have hδi : (centralDelta f (C x a) a).im = 0 := by
    have hh := congrArg Complex.im hδc
    simp only [Complex.conj_im] at hh
    linarith
  simp [Complex.div_im,hDi,hδi]

lemma central_density_continuous (f : Flux) (C : ℂ → ℝ → ℂ) (x : ℂ)
    (hb : ∀ a, ‖C x a‖ ≤ centralRadius f)
    (hloc : ∀ a : ℝ, ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (x,(a:ℂ)) ∧
      (fun q : ℂ × ℝ => C q.1 q.2) =ᶠ[𝓝 (x,a)] (fun q => G (q.1,(q.2:ℂ)))) :
    Continuous (fun a : ℝ => deriv (C · a) x/centralDelta f (C x a) a) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have hh := mixedLevelJet_continuousAt (centralMomentDensity f C 0) (x,a)
    (central_moment_local_extension f C 0 (x,a) (hb a) (hloc a)) 0
  have hc := ContinuousAt.comp (f := fun b : ℝ => (x,b)) (g := centralMomentDensity f C 0)
    hh (continuousAt_const.prodMk continuousAt_id)
  have he : centralMomentDensity f C 0 ∘ (fun b : ℝ => (x,b)) =
      (fun b => deriv (C · b) x/centralDelta f (C x b) b) := by
    funext b
    simp only [Function.comp_apply,centralMomentDensity,pow_zero,one_mul]
  rw [he] at hc
  exact hc


lemma central_u_angle_extension (f : Flux) (C : ℂ → ℝ → ℂ) (x : ℂ) (a : ℝ)
    (hb : ‖C x a‖ ≤ centralRadius f)
    (hloc : ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (x,(a:ℂ)) ∧
      (fun p : ℂ × ℝ => C p.1 p.2) =ᶠ[𝓝 (x,a)] (fun p => G (p.1,(p.2:ℂ)))) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U a ∧ U a = centralU f (C x a) a ∧
      (fun b : ℝ => U b) =ᶠ[𝓝 a] (fun b => centralU f (C x b) b) := by
  obtain ⟨G,hG,he⟩ := mixed_comp_C_extension (complexCentralU f) C (x,a)
    (complex_central_u_regular f (C x a) a hb) hloc
  have he' : (fun p : ℂ × ℝ => centralU f (C p.1 p.2) p.2) =ᶠ[𝓝 (x,a)]
      (fun p => G (p.1,(p.2:ℂ))) := by
    filter_upwards [he] with p hp
    simpa only [complexCentralU_real] using hp
  exact mixed_angle_extension _ x a ⟨G,hG,he'⟩

lemma central_density_angle_extension (f : Flux) (C : ℂ → ℝ → ℂ) (x : ℂ) (a : ℝ)
    (hb : ‖C x a‖ ≤ centralRadius f)
    (hloc : ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (x,(a:ℂ)) ∧
      (fun p : ℂ × ℝ => C p.1 p.2) =ᶠ[𝓝 (x,a)] (fun p => G (p.1,(p.2:ℂ)))) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H a ∧ H a = deriv (C · a) x/centralDelta f (C x a) a ∧
      (fun b : ℝ => H b) =ᶠ[𝓝 a] (fun b => deriv (C · b) x/centralDelta f (C x b) b) := by
  obtain ⟨H,hH,hH0,he⟩ := mixed_angle_extension _ x a (central_moment_local_extension f C 0 (x,a) hb hloc)
  exact ⟨H,hH,by simpa only [centralMomentDensity,pow_zero,one_mul] using hH0,
    by simpa only [centralMomentDensity,pow_zero,one_mul] using he⟩

lemma central_kappa_continuous (f : Flux) : Continuous (kappa f) := by
  by_cases ho : Odd f.q
  · have he : kappa f = fun b : ℝ => ((Real.sin b/2:ℝ):ℂ) := by funext b; simp only [kappa,if_pos ho]
    rw [he]
    fun_prop
  · have he : kappa f = fun _ : ℝ => (1/(2*beta f):ℂ) := by funext b; simp only [kappa,if_neg ho]
    rw [he]
    fun_prop

lemma central_reflection_curve (f : Flux) (c : ℂ) (a : ℝ)
    (hc : ‖c‖ ≤ centralRadius f) (hr : c.im = 0) :
    (centralU f c a,inputZ f a) = complexReflection f (centralU f c a,inputZ f a) := by
  have he : c = (c.re:ℂ) := by apply Complex.ext <;> simp [hr]
  rw [he] at hc ⊢
  exact (complex_reflection_central_real f c.re a hc).symm

lemma central_multiplier_exact (f : Flux) (c : ℂ) (a : ℝ)
    (hc : ‖c‖ ≤ centralRadius f) :
    centralU f c a+Complex.I ≠ 0 ∧ layerMultiplier (centralU f c a) = centralW f c a := by
  have hr := central_r_bound f c a hc
  have hρ := (central_radius_bounds f).2
  have hrs : ‖centralR f c a‖ ≤ 1/6 := by linarith
  have hds := central_delta_distance f c a
  have hdb : ‖centralDelta f c a-1‖ ≤ 1/144 := by
    have hh := mul_self_le_mul_self (norm_nonneg (centralR f c a)) hrs
    nlinarith
  have hb : ‖centralU f c a-Complex.I‖ < 1 := by
    calc
      _ = ‖centralR f c a/2+Complex.I*(centralDelta f c a-1)‖ := by congr 1; simp only [centralU]; ring
      _ ≤ ‖centralR f c a‖/2+‖centralDelta f c a-1‖ := by
        simpa only [norm_div,Complex.norm_ofNat,norm_mul,Complex.norm_I,one_mul] using
          norm_add_le (centralR f c a/2) (Complex.I*(centralDelta f c a-1))
      _ < 1 := by linarith
  have hun : centralU f c a+Complex.I ≠ 0 := by
    intro he
    have hue : centralU f c a = -Complex.I := eq_neg_of_add_eq_zero_left he
    rw [hue,show -Complex.I-Complex.I = -(2:ℂ)*Complex.I by ring] at hb
    norm_num [norm_mul] at hb
  have hdn : 1+centralDelta f c a ≠ 0 := by
    intro he
    have hh := central_delta_plus f c a
    rw [he,norm_zero] at hh
    linarith
  refine ⟨hun,?_⟩
  have hd : centralDelta f c a^2 = 1-centralR f c a^2/4 :=
    Complex.cpow_nat_inv_pow _ (by decide : (2:ℕ) ≠ 0)
  unfold layerMultiplier centralW
  apply (div_eq_div_iff hun (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hdn)).mpr
  dsimp only [centralU]
  linear_combination -2*hd+2*(centralDelta f c a^2-1)*Complex.I_sq

def complexInputZ (f : Flux) (z : ℂ) : ℂ :=
  if Odd f.q then zOdd f*(Complex.sin (z/2)/Complex.cos (z/2))
  else Complex.exp (beta f*z)

lemma complexInputZ_real (f : Flux) (a : ℝ) : complexInputZ f a = inputZ f a := by
  by_cases ho : Odd f.q <;> simp [complexInputZ,inputZ,ho,Complex.ofReal_div]

lemma complexInputZ_analytic (f : Flux) (a : ℝ) (hk : kappa f a ≠ 0) :
    AnalyticAt ℂ (complexInputZ f) a := by
  by_cases ho : Odd f.q
  · have hs : Real.sin a ≠ 0 := by intro he; apply hk; simp [kappa,ho,he]
    have hc : Real.cos (a/2) ≠ 0 := by
      intro he
      apply hs
      rw [show a = a/2+a/2 by ring,Real.sin_add,he]
      ring
    have hcc : Complex.cos ((a:ℂ)/2) ≠ 0 := by
      simpa only [← Complex.ofReal_ofNat,← Complex.ofReal_div,← Complex.ofReal_cos,ne_eq,Complex.ofReal_eq_zero] using hc
    have he : complexInputZ f = fun z : ℂ => zOdd f*(Complex.sin (z/2)/Complex.cos (z/2)) := by funext z; simp only [complexInputZ,if_pos ho]
    rw [he]
    have hhalf : AnalyticAt ℂ (fun z : ℂ => z/2) (a:ℂ) := analyticAt_id.div_const
    exact analyticAt_const.mul ((Complex.analyticAt_sin.comp (f := fun z : ℂ => z/2) hhalf).div (Complex.analyticAt_cos.comp (f := fun z : ℂ => z/2) hhalf) hcc)
  · have he : complexInputZ f = fun z : ℂ => Complex.exp (beta f*z) := by funext z; simp only [complexInputZ,if_neg ho]
    rw [he]
    exact (analyticAt_const.mul analyticAt_id).cexp
lemma inputZ_meromorphic_real (f : Flux) (a : ℝ) : MeromorphicAt (inputZ f) a := by
  by_cases ho : Odd f.q
  · have hhalf : AnalyticAt ℂ (fun z : ℂ => z/2) (a:ℂ) := analyticAt_id.div_const
    have hs : AnalyticAt ℝ (fun b : ℝ => Complex.sin ((b:ℂ)/2)) a :=
      (Complex.analyticAt_sin.comp (f := fun z : ℂ => z/2) hhalf).restrictScalars.comp_of_eq (Complex.ofRealCLM.analyticAt a) rfl
    have hc : AnalyticAt ℝ (fun b : ℝ => Complex.cos ((b:ℂ)/2)) a :=
      (Complex.analyticAt_cos.comp (f := fun z : ℂ => z/2) hhalf).restrictScalars.comp_of_eq (Complex.ofRealCLM.analyticAt a) rfl
    have he : inputZ f = fun b : ℝ => zOdd f*(Complex.sin ((b:ℂ)/2)/Complex.cos ((b:ℂ)/2)) := by
      funext b
      simp [inputZ,ho,Complex.ofReal_div]
    rw [he]
    exact (analyticAt_const.meromorphicAt).mul (hs.meromorphicAt.div hc.meromorphicAt)
  · have he : inputZ f = fun b : ℝ => Complex.exp (beta f*(b:ℂ)) := by funext b; simp [inputZ,ho]
    rw [he]
    have hc : AnalyticAt ℂ (fun z : ℂ => Complex.exp (beta f*z)) (a:ℂ) :=
      (analyticAt_const.mul analyticAt_id).cexp
    exact (hc.restrictScalars.comp_of_eq (Complex.ofRealCLM.analyticAt a) rfl).meromorphicAt
lemma central_base_regular (f : Flux) :
    kappa f (if Odd f.q then Real.pi/2 else 0) ≠ 0 := by
  by_cases ho : Odd f.q
  · simp [ho,kappa,Real.sin_pi_div_two]
  · have hb : beta f ≠ 0 := by simp [beta,Complex.I_ne_zero]
    simp [ho,kappa,hb]
lemma inputZ_return_angle (f : Flux) (a : ℝ) (hk : kappa f a ≠ 0)
    (he : inputZ f a = inputZ f (if Odd f.q then Real.pi/2 else 0)) :
    ∃ n : ℤ, a = (if Odd f.q then Real.pi/2 else 0)+(n:ℝ)*(2*Real.pi) := by
  by_cases ho : Odd f.q
  · have hs : Real.sin a ≠ 0 := by intro he; apply hk; simp [kappa,ho,he]
    have hc : Real.cos (a/2) ≠ 0 := by
      intro he
      apply hs
      rw [show a = a/2+a/2 by ring,Real.sin_add,he]
      ring
    have hz : zOdd f ≠ 0 := by
      have hn : ‖zOdd f‖ = 1 := by simp [zOdd,norm_zpow,(omega_primitive f).norm'_eq_one f.q_pos.ne']
      intro he
      simpa [he] using hn
    have hbase : inputZ f (Real.pi/2) = zOdd f := by
      simp [inputZ,ho,show Real.pi/2/2 = Real.pi/4 by ring,
        Real.sin_pi_div_four,Real.cos_pi_div_four,Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
    simp only [if_pos ho,hbase] at he
    have hh : ((Real.sin (a/2)/Real.cos (a/2):ℝ):ℂ) = 1 :=
      mul_left_cancel₀ hz (by simpa only [inputZ,if_pos ho,mul_one] using he)
    have hhR : Real.sin (a/2)/Real.cos (a/2) = 1 := by exact_mod_cast hh
    have hsc : Real.sin (a/2) = Real.cos (a/2) := (div_eq_one_iff_eq hc).mp hhR
    have hzero : Real.sin (a/2-Real.pi/4) = 0 := by
      rw [Real.sin_sub,Real.sin_pi_div_four,Real.cos_pi_div_four,hsc]
      ring
    obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hzero
    refine ⟨n,?_⟩
    simp only [if_pos ho]
    linarith
  · have heven : Even f.q := (Nat.even_or_odd f.q).resolve_right ho
    have hh : Complex.exp (beta f*(a:ℂ)) = 1 := by simpa only [inputZ,if_neg ho,Complex.ofReal_zero,mul_zero,Complex.exp_zero] using he
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp hh
    rcases central_beta_values f heven with hb | hb
    · refine ⟨n,?_⟩
      simp only [if_neg ho]
      have hi := congrArg Complex.im hn
      simp only [hb,Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,mul_zero,zero_mul,zero_add,add_zero,mul_one,one_mul,
        Complex.ofReal_ofNat] at hi
      norm_num at hi
      simpa only [mul_assoc,zero_add] using hi
    · refine ⟨-n,?_⟩
      simp only [if_neg ho,Int.cast_neg]
      have hi := congrArg Complex.im hn
      simp only [hb,Complex.mul_im,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,mul_zero,zero_mul,
        zero_add,add_zero,mul_one,one_mul,neg_mul,Complex.ofReal_ofNat] at hi
      norm_num at hi
      linarith

lemma central_local_fixed_germ (f : Flux) (R : ℝ) (C : ℂ → ℝ → ℂ)
    (ha : ∀ a, AnalyticOnNhd ℂ (C · a) (ball 0 R))
    (hb : ∀ z a, ‖z‖ < R → ‖C z a‖ ≤ centralRadius f ∧ z = C z a*centralJ f (C z a) a)
    (hr : ∀ y : ℝ, |y| < R → ∀ a, (C y a).im = 0)
    (hloc : ∀ p : ℂ × ℝ, ‖p.1‖ < R → ∃ G : ℂ × ℂ → ℂ,
      AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧ (fun q : ℂ × ℝ => C q.1 q.2) =ᶠ[𝓝 p]
        (fun q => G (q.1,(q.2:ℂ))))
    (x a : ℝ) (hx : |x| < R) (hk : kappa f a ≠ 0)
    (τ : ℝ ≃o ℝ) (hτ0 : τ a = 0)
    (hτD : ∀ b, HasDerivAt τ (deriv (C · b) x/centralDelta f (C x b) b).re b)
    (hpos : ∀ b, 0 < (deriv (C · b) x/centralDelta f (C x b) b).re) :
    ∃ g : LevelGerm f x, FixedGerm g ∧ AnalyticAt ℂ g.u 0 ∧ AnalyticAt ℂ g.z 0 ∧
      (fun t : ℝ => g.u t) =ᶠ[𝓝 (0:ℝ)] (fun t => centralU f (C x (τ.symm t)) (τ.symm t)) ∧
      (fun t : ℝ => g.z t) =ᶠ[𝓝 (0:ℝ)] (fun t => inputZ f (τ.symm t)) := by
  -- Proposition 8.1 Step 3: the real regular graph, with positive elapsed
  -- time, supplies a moving fixed germ for Proposition 7.3.
  have hxn : ‖(x:ℂ)‖ < R := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx
  let h : ℝ → ℂ := fun b => deriv (C · b) x/centralDelta f (C x b) b
  have hreal (b : ℝ) : (h b).im = 0 := central_inverse_density_real f R C ha hr
    (fun z a hz => (hb z a hz).1) x hx b
  have hcast (b : ℝ) : h b = ((h b).re:ℂ) := by apply Complex.ext <;> simp [hreal]
  obtain ⟨U,hU,hU0,hUe⟩ := central_u_angle_extension f C x a (hb x a hxn).1 (hloc (x,a) hxn)
  obtain ⟨H,hH,hH0,hHe⟩ := central_density_angle_extension f C x a (hb x a hxn).1 (hloc (x,a) hxn)
  let Z := complexInputZ f
  have hZ : AnalyticAt ℂ Z a := complexInputZ_analytic f a hk
  have hZ0 : Z a = inputZ f a := complexInputZ_real f a
  have hu : U a ≠ 0 := by rw [hU0]; exact (centralU_inverse f (C x a) a).1
  have hz : Z a ≠ 0 := by rw [hZ0]; exact (incidentQ_regular f a hk).1
  have hHn : H a ≠ 0 := by
    rw [hH0]
    intro he
    have hh := hpos a
    rw [he,Complex.zero_re] at hh
    exact lt_irrefl 0 hh
  have hHr : (fun b : ℝ => H b) =ᶠ[𝓝 a] (fun b => ((h b).re:ℂ)) := by
    filter_upwards [hHe] with b hb
    exact hb.trans (hcast b)
  obtain ⟨S,A,hS,hS0,_,hA,hA0,hSD,_,hLeft,hAD⟩ := analytic_elapsed_inverse H a hH hHn
  have hSa : S a = (τ a:ℂ) := by rw [hS0,hτ0,Complex.ofReal_zero]
  have hSr := real_primitive_agreement S H (fun b => (h b).re) τ a hSa hSD hHr hτD
  have hAr := inverse_real_agreement S A τ a hτ0 hLeft hSr
  have hmR : Tendsto Complex.ofReal (𝓝 a) (𝓝 (a:ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto
  have hregR : ∀ᶠ b : ℝ in 𝓝 a,
      D f (U b) (Z b) = (4*x:ℂ) ∧
      HasDerivAt (fun c : ℝ => U c) (H b*(flowVelocity f (U b,Z b)).1) b ∧
      HasDerivAt (fun c : ℝ => Z c) (H b*(flowVelocity f (U b,Z b)).2) b := by
    filter_upwards [hUe.eventually_nhds,hHe,(central_kappa_continuous f).continuousAt.eventually_ne hk] with b hUb hHb hkb
    have hUb' : (fun c : ℝ => U c) =ᶠ[𝓝 b] (fun c => centralU f (C x c) c) := hUb
    have heU : U b = centralU f (C x b) b := hUb'.self_of_nhds
    have heZ (b : ℝ) : Z b = inputZ f b := complexInputZ_real f b
    have hv := central_real_curve_velocity f R C ha hb hloc x b hx hkb
    refine ⟨?_,?_,?_⟩
    · rw [heU,heZ,central_level f (C x b) b hkb,mul_assoc,← (hb x b hxn).2]
    · rw [heU,heZ,hHb]
      exact hv.1.congr_of_eventuallyEq hUb'
    · rw [heU,heZ,hHb]
      exact hv.2.congr_of_eventuallyEq (Filter.Eventually.of_forall heZ)
  have hreg := complex_flow_identity f x a U Z H hU hZ hH hu hz hregR
  have hzder : deriv Z a = inputZ f a/(2*kappa f a) := by
    have hh := hZ.differentiableAt.hasDerivAt.comp_ofReal
    have heZ : (fun b : ℝ => Z b) =ᶠ[𝓝 a] inputZ f := Filter.Eventually.of_forall (complexInputZ_real f)
    exact (hh.congr_of_eventuallyEq heZ.symm).unique (centralZ_hasDerivAt f a hk)
  have hzmove : deriv Z a ≠ 0 := by rw [hzder]; exact div_ne_zero (incidentQ_regular f a hk).1 (mul_ne_zero (by norm_num) hk)
  obtain ⟨g,hgu,hgz,hguA,hgzA⟩ := analytic_reparametrized_germ f x a U Z H A hU hZ hH hu hz hHn hA hA0 hAD hreg hzmove
  have hInv0 : τ.symm 0 = a := by rw [← hτ0,τ.symm_apply_apply]
  have hInv : Tendsto τ.symm (𝓝 (0:ℝ)) (𝓝 a) := by simpa only [hInv0] using (τ.symm.continuous.continuousAt (x := 0)).tendsto
  have hgur : (fun t : ℝ => g.u t) =ᶠ[𝓝 (0:ℝ)] (fun t => centralU f (C x (τ.symm t)) (τ.symm t)) := by
    filter_upwards [hAr,hInv.eventually hUe] with t ht hs
    rw [hgu,Function.comp_apply,ht]
    exact hs
  have hgzr : (fun t : ℝ => g.z t) =ᶠ[𝓝 (0:ℝ)] (fun t => inputZ f (τ.symm t)) := by
    filter_upwards [hAr] with t ht
    rw [hgz,Function.comp_apply,ht]
    exact complexInputZ_real f _
  have hgU0 : g.u 0 = centralU f (C x a) a := by rw [hgu,Function.comp_apply,hA0,hU0]
  have hgZ0 : g.z 0 = inputZ f a := by rw [hgz,Function.comp_apply,hA0,hZ0]
  have hnU : g.u 0+Complex.I ≠ 0 := by rw [hgU0]; exact (central_multiplier_exact f (C x a) a (hb x a hxn).1).1
  let w : ℂ → ℂ := fun t => layerMultiplier (g.u t)
  have hw : AnalyticAt ℂ w 0 := (hguA.sub analyticAt_const).div (hguA.add analyticAt_const) hnU
  have hwb : ‖w 0‖ < 1 := by
    change ‖layerMultiplier (g.u 0)‖ < 1
    rw [hgU0,(central_multiplier_exact f (C x a) a (hb x a hxn).1).2]
    have hh := central_scalar_bounds f (C x a) a (hb x a hxn).1
    linarith [hh.1,hh.2.1]
  have hfixedR : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), (g.u t,g.z t) = complexReflection f (g.u t,g.z t) := by
    filter_upwards [hgur,hgzr] with t ht hs
    rw [ht,hs]
    exact central_reflection_curve f (C x (τ.symm t)) _ (hb x _ hxn).1 (hr x hx _)
  have hfixed := reflection_fixed_complex_germ f g.u g.z hguA hgzA
    (by rw [hgU0]; exact (centralU_inverse f (C x a) a).1)
    (by rw [hgZ0]; exact (incidentQ_regular f a hk).1) hfixedR
  exact ⟨g,⟨w,hw,hwb,Filter.Eventually.of_forall (fun _ => rfl),hfixed.filter_mono nhdsWithin_le_nhds⟩,
    hguA,hgzA,hgur,hgzr⟩
lemma central_clock_analytic (f : Flux) (R : ℝ) (C : ℂ → ℝ → ℂ)
    (ha : ∀ a, AnalyticOnNhd ℂ (C · a) (ball 0 R))
    (hb : ∀ z a, ‖z‖ < R → ‖C z a‖ ≤ centralRadius f)
    (hr : ∀ y : ℝ, |y| < R → ∀ a, (C y a).im = 0)
    (hloc : ∀ p : ℂ × ℝ, ‖p.1‖ < R → ∃ G : ℂ × ℂ → ℂ,
      AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧ (fun q : ℂ × ℝ => C q.1 q.2) =ᶠ[𝓝 p]
        (fun q => G (q.1,(q.2:ℂ))))
    (x : ℝ) (hx : |x| < R) (τ : ℝ → ℝ)
    (hτD : ∀ b, HasDerivAt τ (deriv (C · b) x/centralDelta f (C x b) b).re b)
    (hpos : ∀ b, 0 < (deriv (C · b) x/centralDelta f (C x b) b).re) :
    ∀ a, AnalyticAt ℝ (fun b => (τ b:ℂ)) a := by
  apply real_clock_analytic τ _ hτD
  intro a
  have hxn : ‖(x:ℂ)‖ < R := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx
  obtain ⟨H,hH,hH0,hHe⟩ := central_density_angle_extension f C x a (hb x a hxn) (hloc (x,a) hxn)
  refine ⟨H,hH,?_,?_⟩
  · rw [hH0]
    intro he
    have hp := hpos a
    rw [he,Complex.zero_re] at hp
    exact lt_irrefl 0 hp
  · filter_upwards [hHe] with b hbH
    rw [hbH]
    apply Complex.ext <;> simp [central_inverse_density_real f R C ha hr hb x hx b]

lemma central_orbit_global_match (f : Flux) (R : ℝ) (C : ℂ → ℝ → ℂ)
    (ha : ∀ a, AnalyticOnNhd ℂ (C · a) (ball 0 R))
    (hb : ∀ z a, ‖z‖ < R → ‖C z a‖ ≤ centralRadius f)
    (hr : ∀ y : ℝ, |y| < R → ∀ a, (C y a).im = 0)
    (hloc : ∀ p : ℂ × ℝ, ‖p.1‖ < R → ∃ G : ℂ × ℂ → ℂ,
      AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧ (fun q : ℂ × ℝ => C q.1 q.2) =ᶠ[𝓝 p]
        (fun q => G (q.1,(q.2:ℂ))))
    (x a : ℝ) (hx : |x| < R) (τ : ℝ ≃o ℝ) (hτ0 : τ a = 0)
    (hτD : ∀ b, HasDerivAt τ (deriv (C · b) x/centralDelta f (C x b) b).re b)
    (hpos : ∀ b, 0 < (deriv (C · b) x/centralDelta f (C x b) b).re)
    (Γ : RotationCircle f x) (g : LevelGerm f x)
    (hgU : AnalyticAt ℂ g.u 0) (hgZ : AnalyticAt ℂ g.z 0)
    (heU : Γ.orbit.u =ᶠ[𝓝[≠] (0:ℂ)] g.u) (heZ : Γ.orbit.z =ᶠ[𝓝[≠] (0:ℂ)] g.z)
    (hgu : (fun t : ℝ => g.u t) =ᶠ[𝓝 (0:ℝ)] (fun t => centralU f (C x (τ.symm t)) (τ.symm t)))
    (hgz : (fun t : ℝ => g.z t) =ᶠ[𝓝 (0:ℝ)] (fun t => inputZ f (τ.symm t))) :
    (∀ b, Γ.orbit.u (τ b) = centralU f (C x b) b) ∧
    (∀ b, kappa f b ≠ 0 → Γ.orbit.z (τ b) = inputZ f b) ∧
    (∀ b, Γ.w (τ b) = centralW f (C x b) b) := by
  -- Proposition 8.1 Step 3: uniqueness continues the local solution
  -- around the incident circle, with meromorphic germs at the channels.
  have hxn : ‖(x:ℂ)‖ < R := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hx
  have hτA := central_clock_analytic f R C ha hb hr hloc x hx τ hτD hpos
  have heUf := ((Γ.orbit.u_meromorphic (mem_univ 0)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hgU.meromorphicNFAt).mp heU
  have heZf := ((Γ.orbit.z_meromorphic (mem_univ 0)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hgZ.meromorphicNFAt).mp heZ
  have hm : Tendsto (fun t : ℝ => (τ t:ℂ)) (𝓝 a) (𝓝 (0:ℂ)) := by
    simpa only [hτ0,Complex.ofReal_zero] using (hτA a).continuousAt.tendsto
  have hmR : Tendsto τ (𝓝 a) (𝓝 (0:ℝ)) := by simpa only [hτ0] using (τ.continuous.continuousAt (x := a)).tendsto
  have heUa : (fun b : ℝ => Γ.orbit.u (τ b)) =ᶠ[𝓝 a] (fun b => centralU f (C x b) b) := by
    filter_upwards [hm.eventually heUf,hmR.eventually hgu] with b ht hs
    exact ht.trans (by simpa only [τ.symm_apply_apply] using hs)
  have heZa : (fun b : ℝ => Γ.orbit.z (τ b)) =ᶠ[𝓝 a] inputZ f := by
    filter_upwards [hm.eventually heZf,hmR.eventually hgz] with b ht hs
    exact ht.trans (by simpa only [τ.symm_apply_apply] using hs)
  have huM (b : ℝ) : MeromorphicAt (fun c : ℝ => Γ.orbit.u (τ c)) b :=
    (Γ.orbit.u_meromorphic (mem_univ (τ b:ℂ))).meromorphicAt.comp_analyticAt
      (g := fun c : ℝ => (τ c:ℂ)) (hτA b)
  have hzM (b : ℝ) : MeromorphicAt (fun c : ℝ => Γ.orbit.z (τ c)) b :=
    (Γ.orbit.z_meromorphic (mem_univ (τ b:ℂ))).meromorphicAt.comp_analyticAt
      (g := fun c : ℝ => (τ c:ℂ)) (hτA b)
  have huA (b : ℝ) : AnalyticAt ℝ (fun c => centralU f (C x c) c) b :=
    central_curve_u_analytic f C x b (hb x b hxn) (hloc (x,b) hxn)
  have heUall := meromorphic_real_continuation _ _ huM (fun b => (huA b).meromorphicAt) a
    (heUa.filter_mono nhdsWithin_le_nhds)
  have heZall := meromorphic_real_continuation _ _ hzM (inputZ_meromorphic_real f) a
    (heZa.filter_mono nhdsWithin_le_nhds)
  have huall (b : ℝ) := meromorphic_clock_point Γ.orbit.u _ τ b
    (Γ.orbit.u_meromorphic (mem_univ (τ b:ℂ))) (huA b).continuousAt (heUall b)
  refine ⟨fun b => (huall b).2,?_,?_⟩
  · intro b hkb
    exact (meromorphic_clock_point Γ.orbit.z _ τ b (Γ.orbit.z_meromorphic (mem_univ (τ b:ℂ)))
      (centralZ_hasDerivAt f b hkb).continuousAt (heZall b)).2
  · intro b
    have hun : Γ.orbit.u (τ b) ≠ -Complex.I := by
      rw [(huall b).2]
      intro he
      have hn := (central_multiplier_exact f (C x b) b (hb x b hxn)).1
      apply hn
      rw [he,neg_add_cancel]
    rw [Γ.orbit_w,Γ.orbit.multiplier _ (huall b).1 hun,(huall b).2]
    exact (central_multiplier_exact f (C x b) b (hb x b hxn)).2
lemma central_multiplier_ne_zero (f : Flux) (c : ℂ) (a : ℝ) (hc : c ≠ 0)
    (hk : kappa f a ≠ 0) : centralW f c a ≠ 0 := by
  have hq : (f.q:ℂ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have hr : centralR f c a ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) hk) hc) hq
  have hd : 1+centralDelta f c a ≠ 0 := by
    intro he
    have hh := central_delta_plus f c a
    rw [he,norm_zero] at hh
    linarith
  exact div_ne_zero hr (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hd)

lemma central_elapsed_period (f : Flux) (C : ℂ → ℝ → ℂ) (x : ℝ) (hx : 0 < |x|)
    (hper : ∀ z, Function.Periodic (C z) (2*Real.pi))
    (hroot : ∀ a, (x:ℂ) = C x a*centralJ f (C x a) a)
    (τ : ℝ ≃o ℝ) (hτ0 : τ (if Odd f.q then Real.pi/2 else 0) = 0)
    (P : ℝ) (hp : ∀ b, τ (b+2*Real.pi) = τ b+P)
    (Γ : RotationCircle f x)
    (hu : ∀ b, Γ.orbit.u (τ b) = centralU f (C x b) b)
    (hz : ∀ b, kappa f b ≠ 0 → Γ.orbit.z (τ b) = inputZ f b)
    (hw : ∀ b, Γ.w (τ b) = centralW f (C x b) b) : P = Γ.T := by
  -- Proposition 8.1 Step 3: the graph makes one simple circuit.
  -- Its incident coordinate returns precisely after an integral full turn,
  -- so its positive elapsed time is the reflection circle's least period.
  let a : ℝ := if Odd f.q then Real.pi/2 else 0
  have haκ : kappa f a ≠ 0 := central_base_regular f
  have hP : 0 < P := by
    have hh := τ.strictMono (show a < a+2*Real.pi by linarith [Real.pi_pos])
    rw [hp,hτ0,zero_add] at hh
    exact hh
  have hup (b : ℝ) : centralU f (C x (b+2*Real.pi)) (b+2*Real.pi) = centralU f (C x b) b := by
    simp only [hper x b,centralU,centralDelta,centralR,central_kappa_periodic f b]
  have hinv0 : τ.symm 0 = a := by rw [← hτ0,τ.symm_apply_apply]
  have hm : Tendsto τ.symm (𝓝 (0:ℝ)) (𝓝 a) := by
    simpa only [hinv0] using (τ.symm.continuous.continuousAt (x := 0)).tendsto
  have hreturn : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), Γ.orbit.u (t+P) = Γ.orbit.u t ∧ Γ.orbit.z (t+P) = Γ.orbit.z t := by
    filter_upwards [hm.eventually ((central_kappa_continuous f).continuousAt.eventually_ne haκ)] with t ht
    have htk : kappa f (τ.symm t+2*Real.pi) ≠ 0 := by rw [central_kappa_periodic]; exact ht
    have he : τ (τ.symm t+2*Real.pi) = t+P := by rw [hp,τ.apply_symm_apply]
    constructor
    · rw [← Complex.ofReal_add,← he,hu,hup,← hu,τ.apply_symm_apply]
    · rw [← Complex.ofReal_add,← he,hz _ htk,central_input_periodic,← hz _ ht,τ.apply_symm_apply]
  have hn : ∃ n : ℤ, P = n*Γ.T := rotation_real_return f x Γ P hreturn
  let b := τ.symm Γ.T
  have hbn : kappa f b ≠ 0 := by
    have hcn : C x a ≠ 0 := by
      intro he
      have hh := hroot a
      rw [he,zero_mul] at hh
      have hxr : x = 0 := by exact_mod_cast hh
      rw [hxr,abs_zero] at hx
      exact lt_irrefl 0 hx
    have hwn := central_multiplier_ne_zero f (C x a) a hcn haκ
    have hew : centralW f (C x b) b = centralW f (C x a) a := by
      rw [← hw b,← hw a,hτ0]
      change Γ.w (τ (τ.symm Γ.T)) = Γ.w 0
      rw [τ.apply_symm_apply]
      simpa only [zero_add] using Γ.periodic 0
    intro heκ
    apply hwn
    rw [← hew]
    simp [centralW,centralR,heκ]
  have heb : inputZ f b = inputZ f a := by
    rw [← hz b hbn,← hz a haκ,hτ0]
    change Γ.orbit.z (τ (τ.symm Γ.T)) = Γ.orbit.z 0
    rw [τ.apply_symm_apply]
    exact (rotation_period_values f x Γ).2
  obtain ⟨m,hm⟩ := inputZ_return_angle f b hbn heb
  have hmT : Γ.T = (m:ℝ)*P := by
    have hh := quasiperiod_integer τ (2*Real.pi) P hp m a
    rw [← hm,hτ0,zero_add] at hh
    simpa only [b,τ.apply_symm_apply] using hh
  exact positive_mutual_integer_multiples P Γ.T hP Γ.positive_period hn ⟨m,hmT⟩

end GraphOrbitTools

/-- Proposition 8.1, the uniform-in-angle analytic graph and all three jets. -/
theorem central_graph (f : Flux) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∃ C : ℂ → ℝ → ℂ,
      (∀ x, Function.Periodic (C x) (2*Real.pi)) ∧
      (∀ α, AnalyticOnNhd ℂ (C · α) (Metric.ball 0 ε)) ∧
      (∀ a : ℝ × ℝ, |a.1| < ε → AnalyticAt ℝ (fun b : ℝ × ℝ => C b.1 b.2) a) ∧
      (∀ α, C 0 α = 0) ∧
      (∀ x α, ‖x‖ < ε → x = C x α*centralJ f (C x α) α ∧
        ‖C x α-x‖ ≤ A*‖x‖^2 ∧
        ‖centralW f (C x α) α - (-Complex.I*kappa f α/f.q)*x‖ ≤ A*‖x‖^2 ∧
        ‖deriv (C · α) x/centralDelta f (C x α) α-1‖ ≤ A*‖x‖) ∧
      (∀ x : ℝ, |x| < ε → ∀ α : ℝ, (C x α).im = 0) ∧
      (∀ x : ℝ, 0 < |x| → |x| < ε → ∃ Γ : RotationCircle f x,
        (∃ τ : ℝ → ℝ, Continuous τ ∧
          (∀ α, HasDerivAt τ (deriv (C · α) x/centralDelta f (C x α) α).re α ∧
            0 < (deriv (C · α) x/centralDelta f (C x α) α).re ∧
            Γ.w (τ α) = centralW f (C x α) α ∧
            Γ.orbit.u (τ α) = centralU f (C x α) α ∧
            (kappa f α ≠ 0 → Γ.orbit.z (τ α) = inputZ f α) ∧
            τ (α+2*Real.pi) = τ α+Γ.T)) ∧
        ∀ ℓ : ℤ, B f ℓ (4*x) = (2*Real.pi:ℂ)⁻¹ *
          ∫ α in (0:ℝ)..2*Real.pi,
            centralW f (C x α) α^ℓ.natAbs *
              (deriv (C · α) x/centralDelta f (C x α) α)) := by
  -- Proposition 8.1 Steps 1--3: the uniformly normalized analytic graph
  -- and its jets; positive elapsed time identifies its reflection circle.
  obtain ⟨R,A,hR,hR1,hA,C,hper,ha,haR,h0,hj,hr,hpos,hloc⟩ := central_inverse_with_jets f
  let ε : ℝ := min R (1/(2*A))
  have hε : 0 < ε := lt_min hR (by positivity)
  have hεR : ε ≤ R := min_le_left _ _
  have hεA : ε ≤ 1/(2*A) := min_le_right _ _
  have hb : ∀ z a, ‖z‖ < R → ‖C z a‖ ≤ centralRadius f ∧ z = C z a*centralJ f (C z a) a :=
    fun z a hz => ⟨(hj z a hz).1.le,(hj z a hz).2.1⟩
  have hloc' : ∀ p : ℂ × ℝ, ‖p.1‖ < R → ∃ G : ℂ × ℂ → ℂ,
      AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧ (fun q : ℂ × ℝ => C q.1 q.2) =ᶠ[𝓝 p]
        (fun q => G (q.1,(q.2:ℂ))) := fun p hp => hloc p.1 hp p.2
  refine ⟨ε,A,hε,hA,C,hper,fun a => (ha a).mono (Metric.ball_subset_ball hεR),
    fun a ha => haR a (ha.trans_le hεR),h0,fun z a hz => (hj z a (hz.trans_le hεR)).2,
    fun x hx => hr x (hx.trans_le hεR),?_⟩
  intro x hx hxε
  have hxR := hxε.trans_le hεR
  have hxn : ‖(x:ℂ)‖ < R := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hxR
  let H : ℝ → ℂ := fun a => deriv (C · a) x/centralDelta f (C x a) a
  have hHc : Continuous H := central_density_continuous f C x (fun a => (hb x a hxn).1)
    (fun a => hloc' (x,a) hxn)
  have hlow (a : ℝ) : 1/2 ≤ (H a).re := by
    have hn : ‖(x:ℂ)‖ < ε := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hxε
    have hh := (hj x a hxn).2.2.2.2
    have hs : A*‖(x:ℂ)‖ < 1/2 := by
      have ht := (lt_div_iff₀ (by positivity : 0 < 2*A)).mp (hn.trans_le hεA)
      nlinarith
    have hre := Complex.re_le_norm (1-H a)
    rw [Complex.sub_re,Complex.one_re,norm_sub_rev] at hre
    change ‖H a-1‖ ≤ A*‖(x:ℂ)‖ at hh
    linarith
  have hHper : Function.Periodic (fun a => (H a).re) (2*Real.pi) := by
    intro a
    have he : (fun z => C z (a+2*Real.pi)) = (fun z => C z a) := funext (fun z => hper z a)
    dsimp only [H]
    rw [he]
    simp only [centralDelta,centralR,central_kappa_periodic f a,hper x a]
  let base : ℝ := if Odd f.q then Real.pi/2 else 0
  obtain ⟨τ,hτ0,hτD⟩ := positive_elapsed_clock (fun a => (H a).re) base (1/2) (by norm_num)
    (Complex.continuous_re.comp hHc) hlow
  have hp : ∀ a, τ (a+2*Real.pi) = τ a+∫ t in (0:ℝ)..2*Real.pi, (H t).re :=
    elapsed_clock_quasiperiodic _ τ _ (Complex.continuous_re.comp hHc) hHper hτD
  obtain ⟨g,hfixed,hgU,hgZ,hgur,hgzr⟩ := central_local_fixed_germ f R C ha hb hr hloc' x base hxR
    (central_base_regular f) τ hτ0 hτD (hpos x hxR)
  have hx1 : |x| < 1 := hxR.trans_le hR1
  obtain ⟨Γ,heU,heZ⟩ := (input_rotation_interface.2 f x hx hx1).2 g hfixed
  obtain ⟨hu,hz,hw⟩ := central_orbit_global_match f R C ha (fun z a hz => (hb z a hz).1)
    hr hloc' x base hxR τ hτ0 hτD (hpos x hxR) Γ g hgU hgZ heU heZ hgur hgzr
  have hPT := central_elapsed_period f C x hx hper (fun a => (hb x a hxn).2) τ hτ0 _ hp Γ hu hz hw
  have hpT (a : ℝ) : τ (a+2*Real.pi) = τ a+Γ.T := by rw [hp,hPT]
  refine ⟨Γ,⟨τ,τ.continuous,fun a => ⟨hτD a,hpos x hxR a,hw a,hu a,hz a,hpT a⟩⟩,?_⟩
  intro ℓ
  rw [Γ.layers]
  congr 1
  have hF : Function.Periodic (fun t : ℝ => Γ.w t^ℓ.natAbs) Γ.T := by intro t; exact congrArg (fun z : ℂ => z^ℓ.natAbs) (Γ.periodic t)
  have hreal (a : ℝ) : (H a).im = 0 := central_inverse_density_real f R C ha hr
    (fun z a hz => (hb z a hz).1) x hxR a
  have ht := periodic_time_substitution (fun t => Γ.w t^ℓ.natAbs) Γ.T (2*Real.pi) hF τ H τ.continuous hτD
    (hpos x hxR) hreal (by simpa only [zero_add] using hpT 0)
  rw [ht]
  apply intervalIntegral.integral_congr
  intro a _
  exact congrArg (fun z : ℂ => z^ℓ.natAbs*H a) (hw a)

section CentralMomentProofs
open Metric


lemma central_graph_matches_inverse (f : Flux) (R A : ℝ) (hR : 0 < R) (hA : 0 < A)
    (C : ℂ → ℝ → ℂ)
    (hb : ∀ z a, ‖z‖ < R → z = C z a*centralJ f (C z a) a ∧
      ‖C z a-z‖ ≤ A*‖z‖^2) :
    ∃ η : ℝ, 0 < η ∧ η ≤ R ∧ ∀ x : ℝ, 0 < |x| → |x| < η → ∀ ℓ : ℤ,
      B f ℓ (4*x) = (2*Real.pi:ℂ)⁻¹ * ∫ a in (0:ℝ)..2*Real.pi,
        centralW f (C x a) a^ℓ.natAbs *
          (deriv (C · a) x/centralDelta f (C x a) a) := by
  -- Proposition 8.2 Step 1 uses the uniquely normalised graph of
  -- Proposition 8.1. Local uniqueness identifies any such analytic inverse
  -- with that graph, including the level derivatives in the moment density.
  obtain ⟨ε,B,hε,hB,D,_,_,_,_,hD,_,hΓ⟩ := central_graph f
  obtain ⟨r₀,hr₀,hu⟩ := central_uniform_root_unique f
  let K : ℝ := A+B+3
  have hK : 0 < K := by dsimp [K]; linarith
  let η : ℝ := min R (min ε (min 1 (min r₀ (r₀/K))))
  have hη : 0 < η := lt_min hR (lt_min hε (lt_min one_pos (lt_min hr₀ (by positivity))))
  have hηR : η ≤ R := min_le_left _ _
  have hηε : η ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηr : η ≤ r₀ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hηK : η ≤ r₀/K := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have heq (z : ℂ) (hz : ‖z‖ < η) (a : ℝ) : C z a = D z a := by
    have hn : ‖z‖ < 1 := hz.trans_le hη1
    have hsq : ‖z‖^2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
    have hzK := (lt_div_iff₀ hK).mp (hz.trans_le hηK)
    have hcb := hb z a (hz.trans_le hηR)
    have hdb := hD z a (hz.trans_le hηε)
    have hcl : ‖C z a‖ ≤ ‖C z a-z‖+‖z‖ := by
      calc
        ‖C z a‖ = ‖(C z a-z)+z‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hdl : ‖D z a‖ ≤ ‖D z a-z‖+‖z‖ := by
      calc
        ‖D z a‖ = ‖(D z a-z)+z‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hcsmall : ‖C z a‖ < r₀ := by
      have hh := mul_le_mul_of_nonneg_left hsq hA.le
      have ht : A+1 ≤ K := by dsimp [K]; linarith
      have ht' := mul_le_mul_of_nonneg_right ht (norm_nonneg z)
      nlinarith [hcb.2]
    have hdsmall : ‖D z a‖ < r₀ := by
      have hh := mul_le_mul_of_nonneg_left hsq hB.le
      have ht : B+1 ≤ K := by dsimp [K]; linarith
      have ht' := mul_le_mul_of_nonneg_right ht (norm_nonneg z)
      nlinarith [hdb.2.1]
    exact hu a z _ _ (hz.trans_le hηr) hcsmall hdsmall hcb.1.symm hdb.1.symm
  refine ⟨η,hη,hηR,fun x hx hxη ℓ => ?_⟩
  obtain ⟨Γ,_,hM⟩ := hΓ x hx (hxη.trans_le hηε)
  rw [hM ℓ]
  congr 1
  apply intervalIntegral.integral_congr
  intro a _
  have hn : ‖(x:ℂ)‖ < η := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hxη
  have hd : deriv (C · a) x = deriv (D · a) x := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_ball.mem_nhds (by simpa only [mem_ball,dist_zero_right] using hn :
      (x:ℂ) ∈ ball (0:ℂ) η)] with z hz
    exact heq z (by simpa only [mem_ball,dist_zero_right] using hz) a
  dsimp only
  rw [heq x hn a,hd]

lemma angular_average_norm_le (h : ℝ → ℂ) (K : ℝ) (hb : ∀ a, ‖h a‖ ≤ K) :
    ‖(2*Real.pi:ℂ)⁻¹ * ∫ a in (0:ℝ)..2*Real.pi, h a‖ ≤ K := by
  have hp : 0 < 2*Real.pi := by positivity
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2*Real.pi)
    (fun a _ => hb a)
  simp only [sub_zero,abs_of_pos hp] at hi
  rw [norm_mul,norm_inv,show (2*Real.pi:ℂ) = ((2*Real.pi:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hp.le)).trans_eq (by
    field_simp [hp.ne'] <;> ring)


lemma scaled_layer_continuous_zero (f : Flux) (ℓ : ℤ) :
    ContinuousAt (fun x : ℝ => B f ℓ (4*x)) 0 := by
  -- Proposition 8.2 Step 1: the analytic stopped scan supplies continuity
  -- at the centre, where the punctured moment identity extends by a limit.
  have hF (p : ℝ × ℝ) (hp : |p.2| < 4) :
      AnalyticAt ℝ (fun kt : ℝ × ℝ => phase (-(ℓ:ℝ)*kt.1)*(R f kt.1 kt.2:ℂ)) p := by
    apply AnalyticAt.mul _ (LayerProofs.response_analytic f p hp)
    have hinner : AnalyticAt ℝ (fun kt : ℝ × ℝ => (-(ℓ:ℝ)*kt.1:ℝ)) p :=
      analyticAt_const.mul analyticAt_fst
    have hcomplex := (Complex.ofRealCLM.analyticAt _).comp hinner
    exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp (hcomplex.mul analyticAt_const)
  have hc : ContinuousAt (B f ℓ) 0 := by
    unfold B
    apply continuousAt_const.mul
    exact (LayerProofs.levelJet_integral_hasDerivAt hF 0 0 (2*Real.pi)
      (by positivity) 0 (by norm_num)).continuousAt
  have hm : ContinuousAt (fun x : ℝ => 4*x) 0 := by fun_prop
  exact ContinuousAt.comp_of_eq (f := fun x : ℝ => 4*x) (g := B f ℓ) hc hm (by simp)

lemma local_complex_fourier_proof (f : Flux) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ F : ℤ → ℂ → ℂ,
      (∀ ℓ, AnalyticOnNhd ℂ (F ℓ) (ball 0 ε)) ∧
      (∀ ℓ (x : ℝ), |x| < ε → F ℓ x = B f ℓ (4*x)) ∧
      (∀ a : ℂ × ℝ, ‖a.1‖ < ε →
        Summable (fun ℓ : ℤ => F ℓ a.1*phase ((ℓ:ℝ)*a.2))) ∧
      (∀ r : ℝ, 0 < r → r < ε →
        TendstoUniformlyOn
          (fun n : ℕ => fun a : ℂ × ℝ => ∑ ℓ ∈ Finset.Icc (-(n:ℤ)) n,
            F ℓ a.1*phase ((ℓ:ℝ)*a.2))
          (fun a => ∑' ℓ : ℤ, F ℓ a.1*phase ((ℓ:ℝ)*a.2)) atTop
          {a | ‖a.1‖ ≤ r}) := by
  -- Proposition 8.2 Step 1: the angular moment average is holomorphic;
  -- |w|<1 gives one summable geometric majorant for all real momenta.
  obtain ⟨R,A,hR,_,hA,C,_,_,_,_,hb,_,_,hloc⟩ := central_inverse_with_jets f
  obtain ⟨η,hη,hηR,hM⟩ := central_graph_matches_inverse f R A hR hA C
    (fun z a hz => ⟨(hb z a hz).2.1,(hb z a hz).2.2.1⟩)
  let ε : ℝ := min η (min (1/4) (1/(4*A)))
  have hε : 0 < ε := lt_min hη (lt_min (by norm_num) (by positivity))
  have hεη : ε ≤ η := min_le_left _ _
  have hεR : ε ≤ R := hεη.trans hηR
  have hε4 : ε ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεA : ε ≤ 1/(4*A) := (min_le_right _ _).trans (min_le_right _ _)
  let F : ℤ → ℂ → ℂ := fun ℓ z => (2*Real.pi:ℂ)⁻¹ *
    ∫ a in (0:ℝ)..2*Real.pi, centralMomentDensity f C ℓ.natAbs (z,a)
  have hFA (ℓ : ℤ) : AnalyticOnNhd ℂ (F ℓ) (ball 0 ε) := by
    have hh := mixed_angular_integral_analytic (centralMomentDensity f C ℓ.natAbs) ε
      (fun p hp => central_moment_local_extension f C ℓ.natAbs p
        (hb p.1 p.2 (hp.trans_le hεR)).1.le (hloc p.1 (hp.trans_le hεR) p.2))
      0 (2*Real.pi) (by positivity)
    exact fun z hz => analyticAt_const.mul (hh z hz)
  have hbound (z : ℂ) (hz : ‖z‖ < ε) (m : ℕ) (a : ℝ) :
      ‖centralMomentDensity f C m (z,a)‖ ≤ 2*(1/2:ℝ)^m := by
    have hJ := hb z a (hz.trans_le hεR)
    have hAx : A*‖z‖ < 1/4 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 4*A)).mp (hz.trans_le hεA)
      nlinarith
    have hq : (1:ℝ) ≤ f.q := by exact_mod_cast f.q_pos
    have hs : ‖-Complex.I*kappa f a/f.q‖ ≤ 1/2 := by
      simp only [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_natCast]
      exact (div_le_div_of_nonneg_right (central_kappa_bound f a) (by linarith : (0:ℝ) ≤ f.q)).trans
        ((div_le_iff₀ (by linarith : (0:ℝ) < f.q)).mpr (by linarith))
    have hw0 : ‖centralW f (C z a) a‖ ≤ A*‖z‖^2+(1/2:ℝ)*‖z‖ := by
      calc
        _ ≤ ‖centralW f (C z a) a-(-Complex.I*kappa f a/f.q)*z‖+
            ‖(-Complex.I*kappa f a/f.q)*z‖ := by
          have ht := norm_add_le (centralW f (C z a) a-(-Complex.I*kappa f a/f.q)*z)
            ((-Complex.I*kappa f a/f.q)*z)
          simpa only [sub_add_cancel] using ht
        _ ≤ _ := add_le_add hJ.2.2.2.1 (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    have hw : ‖centralW f (C z a) a‖ ≤ 1/2 := by
      have hn : ‖z‖ < 1/4 := hz.trans_le hε4
      have ht := mul_le_mul_of_nonneg_right hAx.le (norm_nonneg z)
      nlinarith
    have ht : ‖deriv (C · a) z/centralDelta f (C z a) a‖ ≤ 2 := by
      have hh := norm_add_le (deriv (C · a) z/centralDelta f (C z a) a-1) (1:ℂ)
      rw [sub_add_cancel,norm_one] at hh
      linarith [hJ.2.2.2.2]
    dsimp only [centralMomentDensity]
    rw [norm_mul,norm_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw m) ht (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have hFB (ℓ : ℤ) (z : ℂ) (hz : ‖z‖ < ε) : ‖F ℓ z‖ ≤ 2*(1/2:ℝ)^ℓ.natAbs :=
    angular_average_norm_le _ _ (fun a => hbound z hz ℓ.natAbs a)
  have hmatch (ℓ : ℤ) (x : ℝ) (hx : |x| < ε) (hx0 : x ≠ 0) : F ℓ x = B f ℓ (4*x) :=
    (hM x (abs_pos.mpr hx0) (hx.trans_le hεη) ℓ).symm
  refine ⟨ε,hε,F,hFA,?_,?_,?_⟩
  · intro ℓ x hx
    by_cases hx0 : x = 0
    · subst x
      have he : (fun x : ℝ => F ℓ x) =ᶠ[𝓝[≠] (0:ℝ)] (fun x => B f ℓ (4*x)) := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
          (isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-ε) ε by constructor <;> linarith))] with x hx0 hxn
        exact hmatch ℓ x (abs_lt.mpr hxn) hx0
      have hFc : ContinuousAt (fun x : ℝ => F ℓ x) 0 :=
        ContinuousAt.comp (f := Complex.ofReal) (g := F ℓ)
          (hFA ℓ 0 (mem_ball_self hε)).continuousAt Complex.continuous_ofReal.continuousAt
      exact tendsto_nhds_unique
        (Filter.Tendsto.congr' he (hFc.tendsto.mono_left nhdsWithin_le_nhds))
        ((scaled_layer_continuous_zero f ℓ).tendsto.mono_left nhdsWithin_le_nhds)
    · exact hmatch ℓ x hx hx0
  · intro a ha
    exact (fourier_geometric_convergence (fun ℓ (z : ℂ × ℝ) => F ℓ z.1) Prod.snd
      {z : ℂ × ℝ | ‖z.1‖ < ε} 2 (1/2) (by norm_num) (by norm_num)
      (fun ℓ z hz => hFB ℓ z.1 hz)).1 a ha
  · intro r _ hr
    exact (fourier_geometric_convergence (fun ℓ (z : ℂ × ℝ) => F ℓ z.1) Prod.snd
      {z : ℂ × ℝ | ‖z.1‖ ≤ r} 2 (1/2) (by norm_num) (by norm_num)
      (fun ℓ z hz => hFB ℓ z.1 (hz.trans_lt hr))).2


/-- Proposition 8.2: local uniform convergence in complex scaled level,
uniformly in real momentum. The holomorphic extensions are explicit witnesses. -/
theorem local_complex_fourier (f : Flux) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ F : ℤ → ℂ → ℂ,
      (∀ ℓ, AnalyticOnNhd ℂ (F ℓ) (Metric.ball 0 ε)) ∧
      (∀ ℓ (x : ℝ), |x| < ε → F ℓ x = B f ℓ (4*x)) ∧
      (∀ a : ℂ × ℝ, ‖a.1‖ < ε →
        Summable (fun ℓ : ℤ => F ℓ a.1*phase ((ℓ:ℝ)*a.2))) ∧
      (∀ r : ℝ, 0 < r → r < ε →
        TendstoUniformlyOn
          (fun n : ℕ => fun a : ℂ × ℝ => ∑ ℓ ∈ Finset.Icc (-(n:ℤ)) n,
            F ℓ a.1*phase ((ℓ:ℝ)*a.2))
          (fun a => ∑' ℓ : ℤ, F ℓ a.1*phase ((ℓ:ℝ)*a.2)) atTop
          {a | ‖a.1‖ ≤ r}) := by exact local_complex_fourier_proof f

lemma complex_extension_taylor (h : ℝ → ℂ) (H : ℂ → ℂ)
    (hH : AnalyticAt ℂ H 0) (hc : ContinuousAt h 0)
    (he : (fun x : ℝ => H x) =ᶠ[𝓝[≠] (0:ℝ)] h) (d : ℕ) :
    taylor h d = complexCoeff H d := by
  have hHc : ContinuousAt (fun x : ℝ => H x) 0 :=
    ContinuousAt.comp (f := Complex.ofReal) (g := H) hH.continuousAt
      Complex.continuous_ofReal.continuousAt
  have h0 : H 0 = h 0 := tendsto_nhds_unique
    (Filter.Tendsto.congr' he (hHc.tendsto.mono_left nhdsWithin_le_nhds))
    (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have he' : (fun x : ℝ => H x) =ᶠ[𝓝 (0:ℝ)] h := by
    filter_upwards [eventually_nhdsWithin_iff.mp he] with x hx
    by_cases hx0 : x = 0
    · subst x
      exact h0
    · exact hx hx0
  calc
    taylor h d = taylor (fun x : ℝ => H x) d := by
      unfold taylor
      rw [he'.iteratedDeriv_eq]
    _ = _ := LayerProofs.real_taylor_complexCoeff H d hH

lemma central_moment_taylor_integral (f : Flux) (C : ℂ → ℝ → ℂ) (R η : ℝ)
    (hR : 0 < R) (hη : 0 < η) (ℓ : ℤ)
    (hloc : ∀ p : ℂ × ℝ, ‖p.1‖ < R → ∃ G : ℂ × ℂ → ℂ,
      AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧ (fun q : ℂ × ℝ => C q.1 q.2) =ᶠ[𝓝 p]
        (fun q => G (q.1,(q.2:ℂ))))
    (hC : ∀ z a, ‖z‖ < R → ‖C z a‖ ≤ centralRadius f)
    (hM : ∀ x : ℝ, 0 < |x| → |x| < η → B f ℓ (4*x) =
      (2*Real.pi:ℂ)⁻¹ * ∫ a in (0:ℝ)..2*Real.pi, centralMomentDensity f C ℓ.natAbs (x,a))
    (d : ℕ) :
    scaledLayerTaylor f ℓ d = (2*Real.pi:ℂ)⁻¹ * ∫ a in (0:ℝ)..2*Real.pi,
      complexCoeff (fun z => centralMomentDensity f C ℓ.natAbs (z,a)) d := by
  -- Proposition 8.2 Step 1: apply Cauchy coefficient extraction under the
  -- angular average. The complex level derivatives commute with this compact integral.
  let D : ℂ × ℝ → ℂ := centralMomentDensity f C ℓ.natAbs
  have hD (p : ℂ × ℝ) (hp : ‖p.1‖ < R) : ∃ G : ℂ × ℂ → ℂ,
      AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧ D =ᶠ[𝓝 p] (fun q => G (q.1,(q.2:ℂ))) :=
    central_moment_local_extension f C ℓ.natAbs p (hC p.1 p.2 hp) (hloc p hp)
  let H : ℂ → ℂ := fun z => (2*Real.pi:ℂ)⁻¹ * ∫ a in (0:ℝ)..2*Real.pi, D (z,a)
  have hHa : AnalyticAt ℂ H 0 := analyticAt_const.mul
    (mixed_angular_integral_analytic D R hD 0 (2*Real.pi) (by positivity) 0 (mem_ball_self hR))
  have he : (fun x : ℝ => H x) =ᶠ[𝓝[≠] (0:ℝ)] (fun x => B f ℓ (4*x)) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-η) η by constructor <;> linarith))] with x hx0 hxη
    exact (hM x (abs_pos.mpr hx0) (abs_lt.mpr hxη)).symm
  rw [show scaledLayerTaylor f ℓ d = complexCoeff H d from
    complex_extension_taylor _ H hHa (scaled_layer_continuous_zero f ℓ) he d]
  unfold complexCoeff H
  rw [iteratedDeriv_const_mul_field,
    mixed_angular_integral_iteratedDeriv D R hD 0 (2*Real.pi) (by positivity) d 0
      (by simpa only [norm_zero] using hR),intervalIntegral.integral_div]
  ring

lemma complexCoeff_zero_order (W H : ℂ → ℂ) (hW : AnalyticAt ℂ W 0)
    (hH : AnalyticAt ℂ H 0) (hW0 : W 0 = 0) (m d : ℕ) (hd : d < m) :
    complexCoeff (fun z => W z^m*H z) d = 0 := by
  -- The negative-power coefficient in Proposition 8.2 Step 1 vanishes:
  -- W has a zero at the centre, so its m-th power has order at least m.
  have h1 : 1 ≤ analyticOrderAt W 0 :=
    Order.one_le_iff_ne_zero.mpr (hW.analyticOrderAt_ne_zero.mpr hW0)
  have hp : (m:ℕ∞) ≤ analyticOrderAt (fun z => W z^m*H z) 0 := by
    change (m:ℕ∞) ≤ analyticOrderAt (W^m*H) 0
    rw [analyticOrderAt_mul (hW.pow m) hH,analyticOrderAt_pow hW]
    have hh : (m:ℕ∞) ≤ m • analyticOrderAt W 0 := by
      simpa only [nsmul_one] using nsmul_le_nsmul_right h1 m
    exact hh.trans le_self_add
  have hh := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((hW.pow m).mul hH)).mp hp d hd
  change iteratedDeriv d (fun z => W z^m*H z) 0 = 0 at hh
  simp only [complexCoeff,hh,zero_div]



lemma central_W_factor (f : Flux) (C : ℂ) (a : ℝ) :
    centralW f C a = (-Complex.I*kappa f a/f.q)*C*(2/(1+centralDelta f C a)) := by
  -- Proposition 8.2 Step 1: extract the exact first-order factor in C.
  have hq : (f.q:ℂ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have hδ : 1+centralDelta f C a ≠ 0 := by
    intro he
    have hh := central_delta_plus f C a
    rw [he,norm_zero] at hh
    linarith
  dsimp only [centralW,centralR]
  field_simp [hq,hδ,Complex.I_ne_zero] <;> ring_nf <;> simp [Complex.I_sq]

lemma central_coefficient_integral_proof (f : Flux) (ℓ : ℤ) (d : ℕ) (hd : ℓ.natAbs ≤ d) :
    scaledLayerTaylor f ℓ d = (2*Real.pi:ℂ)⁻¹ *
      ∫ a in (0:ℝ)..2*Real.pi,
        (-Complex.I*kappa f a/f.q)^ℓ.natAbs * complexCoeff
          (fun C => (2/(1+centralDelta f C a))^ℓ.natAbs /
            (centralDelta f C a*centralJ f C a^(d+1))) (d-ℓ.natAbs) := by
  -- Proposition 8.2 Step 1: Cauchy extraction under the angular average,
  -- then the simple-zero change of contour variable x=C J(C).
  obtain ⟨R,A,hR,_,hA,C,_,ha,_,h0,hb,_,_,hloc⟩ := central_inverse_with_jets f
  obtain ⟨η,hη,_,hM⟩ := central_graph_matches_inverse f R A hR hA C
    (fun z a hz => ⟨(hb z a hz).2.1,(hb z a hz).2.2.1⟩)
  rw [central_moment_taylor_integral f C R η hR hη ℓ
    (fun p hp => hloc p.1 hp p.2) (fun z a hz => (hb z a hz).1.le)
    (fun x hx hxη => hM x hx hxη ℓ) d]
  congr 1
  apply intervalIntegral.integral_congr
  intro a _
  dsimp only
  have hr : ‖(0:ℂ)‖ ≤ centralRadius f := by simpa only [norm_zero] using (central_radius_bounds f).1.le
  have hc := ha a 0 (mem_ball_self hR)
  have hroot : ∀ᶠ z in 𝓝 (0:ℂ), z = C z a*centralJ f (C z a) a := by
    filter_upwards [ball_mem_nhds (0:ℂ) hR] with z hz
    exact (hb z a (by simpa only [mem_ball,dist_zero_right] using hz)).2.1
  have hD : deriv (C · a) 0 = 1 := central_inverse_deriv_zero f R hR C h0
    (fun b => ha b 0 (mem_ball_self hR)) (fun z b hz => (hb z b hz).2.1) a
  have hW := centralW_analytic f 0 a hr
  have hδ := central_delta_analytic f 0 a hr
  have hH : AnalyticAt ℂ (fun z => centralW f z a^ℓ.natAbs/centralDelta f z a) 0 :=
    (hW.pow _).div hδ (by simp [centralDelta,centralR])
  have hs := inverse_coefficient_substitution (fun z => centralW f z a^ℓ.natAbs/centralDelta f z a)
    (fun z => centralJ f z a) (C · a) hH (centralJ_analytic f 0 a hr) (centralJ_zero f a)
    hc (h0 a) hD hroot d
  have hleft : (fun z => centralMomentDensity f C ℓ.natAbs (z,a)) =
      (fun z => (centralW f (C z a) a^ℓ.natAbs/centralDelta f (C z a) a)*deriv (C · a) z) := by
    funext z
    dsimp only [centralMomentDensity]
    ring
  rw [hleft,hs]
  let I : ℂ → ℂ := fun z => (2/(1+centralDelta f z a))^ℓ.natAbs /
    (centralDelta f z a*centralJ f z a^(d+1))
  have hI : AnalyticAt ℂ I 0 := central_coefficient_analytic f a ℓ.natAbs d 0 (by
    simpa only [mem_closedBall,dist_zero_right,norm_zero] using (central_radius_bounds f).1.le)
  have he : (fun z => (centralW f z a^ℓ.natAbs/centralDelta f z a)/centralJ f z a^(d+1)) =
      (fun z => (-Complex.I*kappa f a/f.q)^ℓ.natAbs*(z^ℓ.natAbs*I z)) := by
    funext z
    rw [central_W_factor]
    dsimp only [I]
    simp only [mul_pow,div_eq_mul_inv]
    ring
  rw [he,LayerProofs.complexCoeff_const_mul,complexCoeff_power_mul I hI ℓ.natAbs d hd]


/-- Proposition 8.2, the coefficient-extraction identity used in its proof. -/
theorem central_coefficient_integral (f : Flux) (ℓ : ℤ) (d : ℕ)
    (hd : ℓ.natAbs ≤ d) :
    scaledLayerTaylor f ℓ d = (2*Real.pi:ℂ)⁻¹ *
      ∫ α in (0:ℝ)..2*Real.pi,
        (-Complex.I*kappa f α/f.q)^ℓ.natAbs * complexCoeff
          (fun C => (2/(1+centralDelta f C α))^ℓ.natAbs /
            (centralDelta f C α*centralJ f C α^(d+1))) (d-ℓ.natAbs) := by exact central_coefficient_integral_proof f ℓ d hd

lemma central_cost_bound (f : Flux) (ℓ : ℤ) (d : ℕ) (hd : ℓ.natAbs ≤ d) :
    ‖scaledLayerTaylor f ℓ d‖ ≤ (4/3:ℝ)^(d+2)*
      (12*Lambda f)^(d-ℓ.natAbs)/(f.q:ℝ)^ℓ.natAbs := by
  -- Proposition 8.2 Step 3: apply Cauchy's estimate to the coefficient
  -- integral at the printed radius, then cancel the angular factor 2^m.
  rw [central_coefficient_integral f ℓ d hd]
  apply angular_average_norm_le
  intro a
  have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  have hs : ‖-Complex.I*kappa f a/f.q‖ ≤ (1/2:ℝ)/f.q := by
    simp only [norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (central_kappa_bound f a) hq.le
  have hρ := (central_radius_bounds f).1
  rw [norm_mul,norm_pow]
  calc
    _ ≤ (((1/2:ℝ)/f.q)^ℓ.natAbs) *
        (((2:ℝ)^ℓ.natAbs*(4/3:ℝ)^(d+2))/centralRadius f^(d-ℓ.natAbs)) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hs _) (central_cauchy_bound f a _ _ _)
        (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [centralRadius,inv_pow,div_pow,mul_pow,one_pow,inv_inv,div_inv_eq_mul]
      field_simp [hq.ne'] <;> ring


lemma central_beta_chi_even (f : Flux) (he : Even f.q) : (chi f:ℂ) = Complex.I*beta f := by
  obtain ⟨m,hm⟩ := he
  have hq : f.q = 2*m := by omega
  have hc : chi f = (-1:ℝ)^m := by
    rw [chi,hq,show Real.pi*(2*m:ℕ)/2 = (m:ℝ)*Real.pi by push_cast; ring]
    exact Real.cos_nat_mul_pi m
  calc
    (chi f:ℂ) = (-1:ℂ)^m := by rw [hc]; push_cast; rfl
    _ = Complex.I^f.q := by rw [hq,pow_mul,Complex.I_sq]
    _ = Complex.I*beta f := by
      rw [beta,← pow_succ',Nat.sub_add_cancel f.q_pos]

lemma central_kappa_laplace (f : Flux) (a : ℝ) :
    -2*Complex.I*kappa f a = (chi f:ℂ)-Complex.I*(Real.sqrt (1-chi f^2):ℂ)*(Real.sin a:ℂ) := by
  -- Proposition 8.2 Step 2 combines both parity classes in Laplace's integrand.
  by_cases ho : Odd f.q
  · rw [LayerProofs.chi_odd_flux f ho]
    simp only [kappa,if_pos ho,zero_pow (by decide : 2 ≠ 0),sub_zero,Real.sqrt_one,
      Complex.ofReal_zero,Complex.ofReal_one,mul_one,zero_sub,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  · have he : Even f.q := (Nat.even_or_odd f.q).resolve_right ho
    have hc := central_beta_chi_even f he
    rcases central_beta_values f he with hb | hb
    · have hchi : chi f = -1 := by
        apply Complex.ofReal_injective
        rw [hc,hb]
        norm_num
      simp [kappa,ho,hchi,hb,div_eq_mul_inv,Complex.inv_I] <;> ring_nf <;> simp [Complex.I_sq]
    · have hchi : chi f = 1 := by
        apply Complex.ofReal_injective
        rw [hc,hb]
        norm_num
      simp [kappa,ho,hchi,hb,div_eq_mul_inv,Complex.inv_I] <;> ring_nf <;> simp [Complex.I_sq]

lemma central_leading_coefficient (f : Flux) (d : ℕ) :
    (2*f.q:ℂ)^d*scaledLayerTaylor f (d:ℤ) d = (LegendreValue d (chi f):ℂ) := by
  -- Proposition 8.2 Step 2: the extracted constant term is 1, leaving
  -- exactly Laplace's integral for the Legendre polynomial.
  have hδ (a : ℝ) : centralDelta f 0 a = 1 := by simp [centralDelta,centralR]
  rw [central_coefficient_integral f (d:ℤ) d (by simp)]
  simp only [Int.natAbs_natCast,Nat.sub_self,complexCoeff,iteratedDeriv_zero,
    Nat.factorial_zero,Nat.cast_one,div_one,hδ,centralJ_zero,one_pow,mul_one]
  norm_num only [show (1+1:ℂ) = 2 by norm_num,div_self (by norm_num : (2:ℂ) ≠ 0),one_pow,mul_one]
  rw [mul_left_comm,← intervalIntegral.integral_const_mul]
  have hi : (∫ a in (0:ℝ)..2*Real.pi,
      (2*f.q:ℂ)^d*(-Complex.I*kappa f a/f.q)^d) =
      ∫ a in (0:ℝ)..2*Real.pi,
        ((chi f:ℂ)-Complex.I*(Real.sqrt (1-chi f^2):ℂ)*(Real.sin a:ℂ))^d := by
    apply intervalIntegral.integral_congr
    intro a _
    dsimp only
    rw [← mul_pow]
    congr 1
    rw [← central_kappa_laplace]
    have hq : (f.q:ℂ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
    field_simp [hq] <;> ring
  rw [hi]
  -- Proposition 8.2 Step 2: sum against t_L^d, integrate the
  -- geometric series, evaluate the generating integral, identify coefficients.
  have hchi : chi f = 0 ∨ chi f = 1 ∨ chi f = -1 := by
    by_cases ho : Odd f.q
    · exact Or.inl (LayerProofs.chi_odd_flux f ho)
    · have he : Even f.q := (Nat.even_or_odd f.q).resolve_right ho
      have hc := central_beta_chi_even f he
      rcases central_beta_values f he with hb | hb
      · right; right
        apply Complex.ofReal_injective
        rw [hc,hb]
        norm_num
      · right; left
        apply Complex.ofReal_injective
        rw [hc,hb]
        norm_num
  exact LayerSteps.laplace_generating (chi f) hchi d


lemma iteratedDeriv_real_scale (h : ℝ → ℂ) (c : ℝ) (d : ℕ) (x : ℝ) :
    iteratedDeriv d (fun y => h (c*y)) x = (c:ℂ)^d*iteratedDeriv d h (c*x) := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    have he : iteratedDeriv d (fun y => h (c*y)) = fun y => (c:ℂ)^d*iteratedDeriv d h (c*y) :=
      funext ih
    rw [iteratedDeriv_succ,he,iteratedDeriv_succ]
    rw [deriv_const_mul_field,deriv_comp_mul_left]
    simp only [Complex.real_smul,pow_succ]
    ring

lemma scaledLayerTaylor_eq_four_pow (f : Flux) (ℓ : ℤ) (d : ℕ) :
    scaledLayerTaylor f ℓ d = (4:ℂ)^d*layerTaylor f ℓ d := by
  -- Proposition 8.2 and Theorem 3.2(iv) use x=t/4; each degree contributes 4^d.
  unfold scaledLayerTaylor layerTaylor taylor
  rw [iteratedDeriv_real_scale]
  simp only [mul_zero,Complex.real_smul,Complex.ofReal_ofNat]
  ring

lemma scaled_taylor_parity (f : Flux) (ℓ : ℤ) (d : ℕ) :
    (-1:ℂ)^d*scaledLayerTaylor f ℓ d = (-1:ℂ)^ℓ*scaledLayerTaylor f ℓ d := by
  -- Proposition 8.2 Step 1: reciprocity supplies the parity of each degree.
  rw [scaledLayerTaylor_eq_four_pow]
  have hh := LayerProofs.taylor_parity f ℓ d
  linear_combination (4:ℂ)^d*hh


lemma scaled_taylor_below_displacement (f : Flux) (ℓ : ℤ) (d : ℕ) (hd : d < ℓ.natAbs) :
    scaledLayerTaylor f ℓ d = 0 := by
  -- Proposition 8.2 Step 1: w vanishes to first order at the centre.
  -- Therefore w^|ℓ| contributes no coefficient in degree d<|ℓ|.
  obtain ⟨R,A,hR,_,hA,C,_,ha,_,h0,hb,_,_,hloc⟩ := central_inverse_with_jets f
  obtain ⟨η,hη,_,hM⟩ := central_graph_matches_inverse f R A hR hA C
    (fun z a hz => ⟨(hb z a hz).2.1,(hb z a hz).2.2.1⟩)
  rw [central_moment_taylor_integral f C R η hR hη ℓ
    (fun p hp => hloc p.1 hp p.2) (fun z a hz => (hb z a hz).1.le)
    (fun x hx hxη => hM x hx hxη ℓ) d]
  have hz (a : ℝ) : complexCoeff (fun z => centralMomentDensity f C ℓ.natAbs (z,a)) d = 0 := by
    have hc := ha a 0 (mem_ball_self hR)
    have hr : ‖(0:ℂ)‖ ≤ centralRadius f := by simpa only [norm_zero] using (central_radius_bounds f).1.le
    have hw : AnalyticAt ℂ (fun z => centralW f (C z a) a) 0 :=
      (centralW_analytic f 0 a hr).comp_of_eq (f := fun z : ℂ => C z a) hc (by simp [h0])
    have hδ : AnalyticAt ℂ (fun z => centralDelta f (C z a) a) 0 :=
      (central_delta_analytic f 0 a hr).comp_of_eq (f := fun z : ℂ => C z a) hc (by simp [h0])
    have hH : AnalyticAt ℂ (fun z => deriv (C · a) z/centralDelta f (C z a) a) 0 :=
      hc.deriv.div hδ (by simp [h0,centralDelta,centralR])
    exact complexCoeff_zero_order _ _ hw hH (by simp [h0,centralW,centralR]) ℓ.natAbs d hd
  simp_rw [hz]
  simp

lemma taylor_cost_proof (f : Flux) (ℓ : ℤ) (d : ℕ) :
    (¬(∃ n : ℕ, d = ℓ.natAbs+2*n) → scaledLayerTaylor f ℓ d = 0) ∧
    ((∃ n : ℕ, d = ℓ.natAbs+2*n) → ‖scaledLayerTaylor f ℓ d‖ ≤ (4/3:ℝ)^(d+2)*
      (12*Lambda f)^(d-ℓ.natAbs)/(f.q:ℝ)^ℓ.natAbs) ∧
    (2*f.q:ℂ)^d*scaledLayerTaylor f (d:ℤ) d = (LegendreValue d (chi f):ℂ) := by
  -- Proposition 8.2 Steps 1–3: negative degrees, reciprocity parity,
  -- Laplace's integral for the leading coefficient, and the uniform Cauchy bound.
  refine ⟨?_,?_,central_leading_coefficient f d⟩
  · intro h
    by_cases hd : ℓ.natAbs ≤ d
    · have hp := scaled_taylor_parity f ℓ d
      rcases Nat.even_or_odd d with he | ho <;>
        rcases Int.even_or_odd ℓ with hle | hlo
      · exfalso
        apply h
        rcases he with ⟨m,hm⟩
        rcases hle.natAbs with ⟨n,hn⟩
        exact ⟨m-n,by omega⟩
      · rw [he.neg_one_pow,hlo.neg_one_zpow] at hp
        linear_combination hp/2
      · rw [ho.neg_one_pow,hle.neg_one_zpow] at hp
        linear_combination -hp/2
      · exfalso
        apply h
        rcases ho with ⟨m,hm⟩
        rcases hlo.natAbs with ⟨n,hn⟩
        exact ⟨m-n,by omega⟩
    · exact scaled_taylor_below_displacement f ℓ d (by omega)
  · rintro ⟨n,hn⟩
    exact central_cost_bound f ℓ d (by omega)


/-- Proposition 8.2, (8.4), and Theorem 3.2(iv):
`B_{d,ℓ}` in x-normalization, with allowed degrees `d = |ℓ| + 2n`. -/
theorem taylor_cost (f : Flux) (ℓ : ℤ) (d : ℕ) :
    (¬(∃ n : ℕ, d = ℓ.natAbs+2*n) → scaledLayerTaylor f ℓ d = 0) ∧
    ((∃ n : ℕ, d = ℓ.natAbs+2*n) → ‖scaledLayerTaylor f ℓ d‖ ≤ (4/3:ℝ)^(d+2)*
      (12*Lambda f)^(d-ℓ.natAbs)/(f.q:ℝ)^ℓ.natAbs) ∧
    (2*f.q:ℂ)^d*scaledLayerTaylor f (d:ℤ) d = (LegendreValue d (chi f):ℂ) := by exact taylor_cost_proof f ℓ d

/-- Remark 8.3: the summed-harmonic Cauchy estimate with its stated radius. -/
theorem summed_harmonics (f : Flux) (C : ℂ) (α : ℝ)
    (hC : ‖C‖ ≤ centralRadius f) :
    ‖centralW f C α‖ ≤ centralRadius f/f.q ∧
    centralRadius f/f.q ≤ 1/12 ∧
    3/4 ≤ ‖centralDelta f C α‖ ∧ 3/4 ≤ ‖centralJ f C α‖ ∧
    ‖2*centralW f C α/(1-centralW f C α)‖ ≤ 4*centralRadius f/f.q := by
  -- Proposition 8.2, Step 3 and Remark 8.3: scalar branch estimates,
  -- the normalized product perturbation, and the geometric sum bound.
  obtain ⟨hw, hr, hδ, hs⟩ := central_scalar_bounds f C α hC
  refine ⟨hw, hr, hδ, ?_, hs⟩
  have hj := centralJ_distance f C α hC
  have ht := norm_sub_norm_le (1:ℂ) (centralJ f C α)
  rw [norm_one, norm_sub_rev] at ht
  linarith


def summedContourIntegrand (f : Flux) (a : ℝ) (d : ℕ) (C : ℂ) : ℂ :=
  (2*centralW f C a/(1-centralW f C a))/(centralDelta f C a*centralJ f C a^(d+1))

lemma summed_contour_analytic (f : Flux) (a : ℝ) (d : ℕ) :
    AnalyticOnNhd ℂ (summedContourIntegrand f a d) (closedBall 0 (centralRadius f)) := by
  intro C hC
  have hn : ‖C‖ ≤ centralRadius f := by simpa only [mem_closedBall,dist_zero_right] using hC
  obtain ⟨hw,hr,hδ,hJ,_⟩ := summed_harmonics f C a hn
  have hwA := centralW_analytic f C a hn
  have hδA := central_delta_analytic f C a hn
  have hJA := centralJ_analytic f C a hn
  have h1ne : 1-centralW f C a ≠ 0 := by
    intro he
    have hh : centralW f C a = 1 := (sub_eq_zero.mp he).symm
    rw [hh,norm_one] at hw
    linarith
  have hδne : centralDelta f C a ≠ 0 := by intro he; rw [he,norm_zero] at hδ; linarith
  have hJne : centralJ f C a ≠ 0 := by intro he; rw [he,norm_zero] at hJ; linarith
  exact ((analyticAt_const.mul hwA).div (analyticAt_const.sub hwA) h1ne).div
    (hδA.mul (hJA.pow _)) (mul_ne_zero hδne (pow_ne_zero _ hJne))

lemma summed_contour_majorant (f : Flux) (a : ℝ) (d : ℕ) (C : ℂ)
    (hC : ‖C‖ ≤ centralRadius f) :
    ‖summedContourIntegrand f a d C‖ ≤ (4*centralRadius f/f.q)*(4/3:ℝ)^(d+2) := by
  -- Remark 8.3: sum the nonzero harmonics first, then apply the very
  -- same Cauchy circle. No individual-harmonic rate is summed here.
  obtain ⟨_,_,hδ,hJ,hgeom⟩ := summed_harmonics f C a hC
  have hρ := (central_radius_bounds f).1
  have hq : (0:ℝ) < f.q := by exact_mod_cast f.q_pos
  have hden : (3/4:ℝ)^(d+2) ≤ ‖centralDelta f C a‖*‖centralJ f C a‖^(d+1) := by
    calc
      _ = (3/4:ℝ)*(3/4:ℝ)^(d+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul hδ (pow_le_pow_left₀ (by norm_num) hJ _) (by positivity) (norm_nonneg _)
  dsimp only [summedContourIntegrand]
  rw [norm_div,norm_mul,norm_pow]
  calc
    _ ≤ (4*centralRadius f/f.q)/(3/4:ℝ)^(d+2) :=
      div_le_div₀ (by positivity) hgeom (by positivity) hden
    _ = _ := by rw [div_eq_mul_inv,← inv_pow]; norm_num

lemma summed_contour_cauchy (f : Flux) (a : ℝ) (d : ℕ) :
    ‖complexCoeff (summedContourIntegrand f a d) d‖ ≤
      ((4*centralRadius f/f.q)*(4/3:ℝ)^(d+2))/centralRadius f^d := by
  have hρ := (central_radius_bounds f).1
  have hf := (summed_contour_analytic f a d).differentiableOn.diffContOnCl_ball subset_rfl
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le d hρ hf
    (fun C hC => summed_contour_majorant f a d C (by
      have he : ‖C‖ = centralRadius f := by simpa only [mem_sphere,dist_zero_right] using hC
      exact he.le))
  unfold complexCoeff
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos d))).mpr
  calc
    _ ≤ _ := hh
    _ = _ := by ring



def summedMomentDensity (f : Flux) (C : ℂ → ℝ → ℂ) (p : ℂ × ℝ) : ℂ :=
  (2*centralW f (C p.1 p.2) p.2/(1-centralW f (C p.1 p.2) p.2))*
    (deriv (C · p.2) p.1/centralDelta f (C p.1 p.2) p.2)

lemma central_summed_density_local_extension (f : Flux) (C : ℂ → ℝ → ℂ) (p : ℂ × ℝ)
    (hC : ‖C p.1 p.2‖ ≤ centralRadius f)
    (hloc : ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧
      (fun q : ℂ × ℝ => C q.1 q.2) =ᶠ[𝓝 p] (fun q => G (q.1,(q.2:ℂ)))) :
    ∃ H : ℂ × ℂ → ℂ, AnalyticAt ℂ H (p.1,(p.2:ℂ)) ∧
      summedMomentDensity f C =ᶠ[𝓝 p] (fun q => H (q.1,(q.2:ℂ))) := by
  -- Remark 8.3: holomorphy is retained after replacing the harmonic
  -- multiplier by the single geometric sum 2w/(1-w).
  obtain ⟨G,hG,he⟩ := hloc
  have hGval : G (p.1,(p.2:ℂ)) = C p.1 p.2 := he.self_of_nhds.symm
  have hm : AnalyticAt ℂ (fun q : ℂ × ℂ => (G q,q.2)) (p.1,(p.2:ℂ)) := hG.prod analyticAt_snd
  have hw := (complex_central_w_regular f (C p.1 p.2) p.2 hC).comp_of_eq hm (by rw [hGval])
  have hδ := (complex_central_delta_regular f (C p.1 p.2) p.2 hC).comp_of_eq hm (by rw [hGval])
  obtain ⟨hWb,hr,hδb,_⟩ := central_scalar_bounds f (C p.1 p.2) p.2 hC
  have hWne : 1-complexCentralW f (G (p.1,(p.2:ℂ)),(p.2:ℂ)) ≠ 0 := by
    rw [hGval,complexCentralW_real]
    intro hh
    have he : centralW f (C p.1 p.2) p.2 = 1 := (sub_eq_zero.mp hh).symm
    rw [he,norm_one] at hWb
    linarith
  have hδne : complexCentralDelta f (G (p.1,(p.2:ℂ)),(p.2:ℂ)) ≠ 0 := by
    rw [hGval,complexCentralDelta_real]
    intro hh
    rw [hh,norm_zero] at hδb
    linarith
  let H : ℂ × ℂ → ℂ := fun q => (2*complexCentralW f (G q,q.2)/(1-complexCentralW f (G q,q.2)))*
    (jointLevelJet G 1 q/complexCentralDelta f (G q,q.2))
  have hH : AnalyticAt ℂ H (p.1,(p.2:ℂ)) :=
    ((analyticAt_const.mul hw).div (analyticAt_const.sub hw) hWne).mul
      ((jointLevelJet_analytic G _ hG 1).div hδ hδne)
  have hd := (mixedLevelJet_congr _ _ p he 1).trans (mixedLevelJet_joint G p hG 1)
  refine ⟨H,hH,?_⟩
  filter_upwards [he,hd] with q hq hqd
  change deriv (C · q.2) q.1 = jointLevelJet G 1 (q.1,(q.2:ℂ)) at hqd
  dsimp only [summedMomentDensity,H]
  rw [← hqd,← hq,complexCentralW_real,complexCentralDelta_real]


lemma central_summed_real_identity (f : Flux) (R A : ℝ) (hR : 0 < R) (hA : 0 < A)
    (C : ℂ → ℝ → ℂ)
    (ha : ∀ a, AnalyticOnNhd ℂ (C · a) (ball 0 R))
    (hr : ∀ x : ℝ, |x| < R → ∀ a : ℝ, (C x a).im = 0)
    (hb : ∀ z a, ‖z‖ < R → ‖C z a‖ ≤ centralRadius f ∧
      z = C z a*centralJ f (C z a) a ∧ ‖C z a-z‖ ≤ A*‖z‖^2)
    (hloc : ∀ p : ℂ × ℝ, ‖p.1‖ < R → ∃ G : ℂ × ℂ → ℂ,
      AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧ (fun q : ℂ × ℝ => C q.1 q.2) =ᶠ[𝓝 p]
        (fun q => G (q.1,(q.2:ℂ)))) :
    ∃ η : ℝ, 0 < η ∧ η ≤ R ∧ ∀ x : ℝ, 0 < |x| → |x| < η →
      (error f x:ℂ) = (2*Real.pi:ℂ)⁻¹ * ∫ a in (0:ℝ)..2*Real.pi, summedMomentDensity f C (x,a) := by
  -- Remark 8.3: subtract the time mean from the Poisson height on the
  -- same reflection circle. Its multiplier becomes 2w/(1-w), the sum of
  -- all nonzero harmonics, before applying any Cauchy estimate.
  obtain ⟨S,B,hS,hB,D,_,_,_,_,hD,_,hΓ⟩ := central_graph f
  obtain ⟨η,hη,hηR,hηS,heq⟩ := central_small_root_agreement f R S A B hR hS hA hB C D
    (fun z a hz => ⟨(hb z a hz).2.1,(hb z a hz).2.2⟩)
    (fun z a hz => ⟨(hD z a hz).1,(hD z a hz).2.1⟩)
  refine ⟨η,hη,hηR,fun x hx hxη => ?_⟩
  have hxn : ‖(x:ℂ)‖ < η := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hxη
  have hxR : |x| < R := hxη.trans_le hηR
  have hxnR := hxn.trans_le hηR
  obtain ⟨Γ,⟨τ,hτ,ht⟩,_⟩ := hΓ x hx (hxη.trans_le hηS)
  let H : ℝ → ℂ := fun a => deriv (C · a) x/centralDelta f (C x a) a
  let W : ℝ → ℂ := fun a => centralW f (C x a) a
  have hder (a : ℝ) : deriv (C · a) x = deriv (D · a) x := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_ball.mem_nhds (by simpa only [mem_ball,dist_zero_right] using hxn :
      (x:ℂ) ∈ ball (0:ℂ) η)] with z hz
    exact heq z (by simpa only [mem_ball,dist_zero_right] using hz) a
  have hHeq (a : ℝ) : H a = deriv (D · a) x/centralDelta f (D x a) a := by
    dsimp only [H]
    rw [hder,heq x hxn a]
  have hτD (a : ℝ) : HasDerivAt τ (H a).re a := by rw [hHeq]; exact (ht a).1
  have hpos (a : ℝ) : 0 < (H a).re := by rw [hHeq]; exact (ht a).2.1
  have hreal (a : ℝ) : (H a).im = 0 := central_inverse_density_real f R C ha hr
    (fun z a hz => (hb z a hz).1) x hxR a
  have hwτ (a : ℝ) : Γ.w (τ a) = W a := by
    dsimp only [W]
    rw [heq x hxn a]
    exact (ht a).2.2.1
  have hp : τ (2*Real.pi) = τ 0+Γ.T := by
    simpa only [zero_add] using (ht 0).2.2.2.2.2
  have hHc : Continuous H := central_density_continuous f C x (fun a => (hb x a hxnR).1)
    (fun a => hloc (x,a) hxnR)
  have hSc : Continuous (fun a : ℝ => summedMomentDensity f C (x,a)) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have hh := mixedLevelJet_continuousAt (summedMomentDensity f C) (x,a)
      (central_summed_density_local_extension f C (x,a) (hb x a hxnR).1 (hloc (x,a) hxnR)) 0
    exact ContinuousAt.comp (f := fun b : ℝ => ((x:ℂ),b)) (g := summedMomentDensity f C)
      hh (continuousAt_const.prodMk continuousAt_id)
  have hwne (a : ℝ) : 1-W a ≠ 0 := by
    obtain ⟨hw,hr,_,_⟩ := central_scalar_bounds f (C x a) a (hb x a hxnR).1
    intro he
    have hh : W a = 1 := (sub_eq_zero.mp he).symm
    change ‖W a‖ ≤ _ at hw
    rw [hh,norm_one] at hw
    linarith
  have hfperiod : Function.Periodic (fun t : ℝ => (1+Γ.w t)/(1-Γ.w t)) Γ.T := by
    intro t
    dsimp only
    rw [Γ.periodic]
  have hh := Γ.height
  rw [periodic_time_substitution _ Γ.T (2*Real.pi) hfperiod τ H hτ hτD hpos hreal hp] at hh
  simp_rw [hwτ] at hh
  have htime := periodic_time_substitution (fun _ : ℝ => (1:ℂ)) Γ.T (2*Real.pi)
    (fun _ => rfl) τ H hτ hτD hpos hreal hp
  simp only [one_mul,intervalIntegral.integral_const,sub_zero,Complex.real_smul,mul_one] at htime
  have hmean : (2*Real.pi:ℂ)⁻¹ * ∫ a in (0:ℝ)..2*Real.pi, H a = (M x:ℂ) := by
    rw [← htime]
    have hm := congrArg Complex.ofReal Γ.mean_time
    push_cast at hm
    simpa only [div_eq_mul_inv,mul_comm] using hm
  have hsplit (a : ℝ) : (1+W a)/(1-W a)*H a = H a+summedMomentDensity f C (x,a) := by
    dsimp only [summedMomentDensity,H,W]
    have hn := hwne a
    dsimp only [W] at hn
    field_simp [hn] <;> ring
  simp_rw [hsplit] at hh
  rw [intervalIntegral.integral_add (hHc.intervalIntegrable _ _) (hSc.intervalIntegrable _ _),mul_add,hmean] at hh
  unfold error
  push_cast
  linear_combination -hh


lemma central_reference_analytic (f : Flux) : AnalyticAt ℝ M 0 := by
  -- Remark 8.3 extracts the profile coefficient at the centre. The
  -- stopped scan and its mean agree with their analytic continuations there.
  obtain ⟨ε,hε,F,hF,he,_,_⟩ := local_complex_fourier f
  have hFc : AnalyticAt ℝ (fun x : ℝ => F 0 x) 0 :=
    ((hF 0 0 (mem_ball_self hε)).restrictScalars (𝕜 := ℝ)).comp_of_eq
      (Complex.ofRealCLM.analyticAt (0:ℝ)) (by simp)
  have hFr : AnalyticAt ℝ (fun x : ℝ => (F 0 x).re) 0 :=
    (Complex.reCLM.analyticAt _).comp (f := fun x : ℝ => F 0 x) hFc
  apply hFr.congr
  filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-min ε 1) (min ε 1) by
    have hp := lt_min hε one_pos
    constructor <;> linarith)] with x hx
  have hn : |x| < min ε 1 := abs_lt.mpr hx
  rw [he 0 x (hn.trans_le (min_le_left _ _)),mean_interface.mean f x
    (abs_lt.mp (hn.trans_le (min_le_right _ _)))]
  simp

lemma central_profile_analytic (f : Flux) : AnalyticAt ℝ (g f) 0 := by
  have hm : AnalyticAt ℝ (fun x : ℝ => ((0:ℝ),4*x)) 0 :=
    analyticAt_const.prod (analyticAt_const.mul analyticAt_id)
  let F : ℝ × ℝ → ℝ := fun p => R f p.1 p.2
  let φ : ℝ → ℝ × ℝ := fun x => (0,4*x)
  have hF : AnalyticAt ℝ F (0,0) := prop7.analytic f 0 0 (by norm_num)
  have hgR : AnalyticAt ℝ (F ∘ φ) 0 := hF.comp_of_eq hm (by simp [φ])
  have hcomp : F ∘ φ = fun x : ℝ => R f 0 (4*x) := rfl
  rw [hcomp] at hgR
  have he : (fun x : ℝ => R f 0 (4*x)) =ᶠ[𝓝 (0:ℝ)] (g f) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 by norm_num)] with x hx
    exact prop7.zero f x hx
  exact hgR.congr he

lemma central_error_analytic (f : Flux) : AnalyticAt ℝ (error f) 0 :=
  (central_profile_analytic f).sub (central_reference_analytic f)


lemma central_summed_coefficient_integral (f : Flux) (d : ℕ) :
    (centreError f d:ℂ) = (2*Real.pi:ℂ)⁻¹ * ∫ a in (0:ℝ)..2*Real.pi,
      complexCoeff (summedContourIntegrand f a d) d := by
  -- Remark 8.3: replace w^|ell| by 2w/(1-w) BEFORE coefficient extraction.
  -- Cauchy extraction and the same simple-zero contour substitution then
  -- give this single integral for the full profile error coefficient.
  obtain ⟨R,A,hR,_,hA,C,_,ha,_,h0,hb,hr,_,hloc⟩ := central_inverse_with_jets f
  have hB (z : ℂ) (a : ℝ) (hz : ‖z‖ < R) : ‖C z a‖ ≤ centralRadius f ∧
      z = C z a*centralJ f (C z a) a ∧ ‖C z a-z‖ ≤ A*‖z‖^2 :=
    ⟨(hb z a hz).1.le,(hb z a hz).2.1,(hb z a hz).2.2.1⟩
  obtain ⟨η,hη,_,hM⟩ := central_summed_real_identity f R A hR hA C ha hr hB
    (fun p hp => hloc p.1 hp p.2)
  let D : ℂ × ℝ → ℂ := summedMomentDensity f C
  have hD (p : ℂ × ℝ) (hp : ‖p.1‖ < R) : ∃ G : ℂ × ℂ → ℂ,
      AnalyticAt ℂ G (p.1,(p.2:ℂ)) ∧ D =ᶠ[𝓝 p] (fun q => G (q.1,(q.2:ℂ))) :=
    central_summed_density_local_extension f C p (hb p.1 p.2 hp).1.le (hloc p.1 hp p.2)
  let F : ℂ → ℂ := fun z => (2*Real.pi:ℂ)⁻¹ * ∫ a in (0:ℝ)..2*Real.pi, D (z,a)
  have hFa : AnalyticAt ℂ F 0 := analyticAt_const.mul
    (mixed_angular_integral_analytic D R hD 0 (2*Real.pi) (by positivity) 0 (mem_ball_self hR))
  have he : (fun x : ℝ => F x) =ᶠ[𝓝[≠] (0:ℝ)] (fun x => (error f x:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-η) η by constructor <;> linarith))] with x hx0 hxη
    exact (hM x (abs_pos.mpr hx0) (abs_lt.mpr hxη)).symm
  have hE := central_error_analytic f
  have hEc : ContinuousAt (fun x : ℝ => (error f x:ℂ)) 0 :=
    ((Complex.ofRealCLM.analyticAt _).comp (f := error f) hE).continuousAt
  have hT := complex_extension_taylor (fun x : ℝ => (error f x:ℂ)) F hFa hEc he d
  rw [LayerProofs.taylor_ofReal (error f) d hE.contDiffAt] at hT
  change (centreError f d:ℂ) = complexCoeff F d at hT
  have hI : complexCoeff F d = (2*Real.pi:ℂ)⁻¹ * ∫ a in (0:ℝ)..2*Real.pi,
      complexCoeff (fun z => D (z,a)) d := by
    unfold complexCoeff F
    rw [iteratedDeriv_const_mul_field,
      mixed_angular_integral_iteratedDeriv D R hD 0 (2*Real.pi) (by positivity) d 0
        (by simpa only [norm_zero] using hR),intervalIntegral.integral_div]
    ring
  rw [hT,hI]
  congr 1
  apply intervalIntegral.integral_congr
  intro a _
  dsimp only
  have hρ0 : ‖(0:ℂ)‖ ≤ centralRadius f := by simpa only [norm_zero] using (central_radius_bounds f).1.le
  have hC := ha a 0 (mem_ball_self hR)
  have hroot : ∀ᶠ z in 𝓝 (0:ℂ), z = C z a*centralJ f (C z a) a := by
    filter_upwards [ball_mem_nhds (0:ℂ) hR] with z hz
    exact (hb z a (by simpa only [mem_ball,dist_zero_right] using hz)).2.1
  have hCD : deriv (C · a) 0 = 1 := central_inverse_deriv_zero f R hR C h0
    (fun b => ha b 0 (mem_ball_self hR)) (fun z b hz => (hb z b hz).2.1) a
  have hW := centralW_analytic f 0 a hρ0
  have hδ := central_delta_analytic f 0 a hρ0
  have hW0 : centralW f 0 a = 0 := by simp [centralW,centralR]
  let h : ℂ → ℂ := fun z => (2*centralW f z a/(1-centralW f z a))/centralDelta f z a
  have hh : AnalyticAt ℂ h 0 :=
    ((analyticAt_const.mul hW).div (analyticAt_const.sub hW) (by simp [hW0])).div hδ
      (by simp [centralDelta,centralR])
  have hs := inverse_coefficient_substitution h (fun z => centralJ f z a) (C · a)
    hh (centralJ_analytic f 0 a hρ0) (centralJ_zero f a) hC (h0 a) hCD hroot d
  have hleft : (fun z => D (z,a)) = fun z => h (C z a)*deriv (C · a) z := by
    funext z
    dsimp only [D,summedMomentDensity,h]
    ring
  rw [hleft,hs]
  congr 1
  funext z
  dsimp only [h,summedContourIntegrand]
  ring

lemma summed_coefficient_rate_proof (d : ℕ) (_hd : 1 ≤ d) :
    UniformOrder (fun f => centreError f d)
      (fun f => centralRadius f ^ (1-(d:ℤ))/(f.q:ℝ)) := by
  -- Remark 8.3: one Cauchy bound on the geometric sum gives one denominator
  -- threshold, uniform in the reduced numerator, with no summation of individual rates.
  refine ⟨4*(4/3:ℝ)^(d+2),by positivity,1,fun f _ => ?_⟩
  have hh := angular_average_norm_le
    (fun a => complexCoeff (summedContourIntegrand f a d) d)
    (((4*centralRadius f/f.q)*(4/3:ℝ)^(d+2))/centralRadius f^d)
    (fun a => summed_contour_cauchy f a d)
  rw [← central_summed_coefficient_integral f d,Complex.norm_real,Real.norm_eq_abs] at hh
  have hρ : centralRadius f ≠ 0 := (central_radius_bounds f).1.ne'
  calc
    _ ≤ _ := hh
    _ = _ := by dsimp only; rw [zpow_sub₀ hρ,zpow_one,zpow_natCast]; ring


/-- Remark 8.3, fixed-degree error with one denominator threshold, uniform in the
reduced numerator. -/
theorem summed_coefficient_rate (d : ℕ) (hd : 1 ≤ d) :
    UniformOrder (fun f => centreError f d)
      (fun f => centralRadius f ^ (1-(d:ℤ))/(f.q:ℝ)) := by exact summed_coefficient_rate_proof d hd

end CentralMomentProofs

end Preprint
end HarperSquare









