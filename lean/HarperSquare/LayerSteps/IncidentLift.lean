import HarperSquare.PreprintCentral

/-! Section 8, regular coordinates: the signed local square root of the
incident matrix, its full-turn sign, and the resolved channel values. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology ContDiff
open Matrix
open HarperSquare.Preprint
namespace HarperSquare.LayerSteps

/-- A fixed square root is used on the entire real lift of the angle.
The even formula uses β=-iχ, hence exp(∓βα/2)=exp(±iχα/2). -/
def incidentVector (f : Flux) (a : ℝ) : Fin 2 → ℂ :=
  if Odd f.q then
    ![(Complex.sqrt (zOdd f))⁻¹*(Real.cos (a/2):ℂ),
      Complex.sqrt (zOdd f)*(Real.sin (a/2):ℂ)]
  else
    ![Complex.sqrt (kappa f 0)*Complex.exp (-beta f*(a:ℂ)/2),
      Complex.sqrt (kappa f 0)*Complex.exp (beta f*(a:ℂ)/2)]

lemma sqrt_square (z : ℂ) : Complex.sqrt z ^ 2 = z :=
  Complex.cpow_nat_inv_pow z (by decide : (2:ℕ) ≠ 0)

/-- The literal symmetric square f fᵀ printed before Proposition 8.1. -/
theorem incidentVector_square (f : Flux) (a : ℝ) :
    incidentQ f a = vecMulVec (incidentVector f a) (incidentVector f a) := by
  have hz : zOdd f ≠ 0 := zpow_ne_zero _ (omega_ne_zero f)
  have hs : Complex.sqrt (zOdd f) ≠ 0 := by
    intro h
    have := sqrt_square (zOdd f)
    have hh : (0:ℂ)=zOdd f := by simpa [h] using this
    exact hz hh.symm
  by_cases ho : Odd f.q
  · have hsin : (Real.sin a:ℂ)/2 =
        (Real.cos (a/2):ℂ)*(Real.sin (a/2):ℂ) := by
      have h := Real.sin_two_mul (a/2)
      rw [show 2*(a/2)=a by ring] at h
      exact_mod_cast (show Real.sin a/2=Real.cos (a/2)*Real.sin (a/2) by linarith)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [incidentQ, incidentVector, ho, vecMulVec_apply,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
    all_goals try rw [hsin]
    all_goals field_simp [hs, hz]
    all_goals ring_nf
    all_goals simp [sqrt_square, ← inv_pow]
    all_goals ring
  · have hk : kappa f a = kappa f 0 := by simp [kappa, ho]
    have he : Complex.exp (-beta f*(a:ℂ)/2)*Complex.exp (beta f*(a:ℂ)/2)=1 := by
      rw [← Complex.exp_add]
      ring_nf
      simp
    have hp : Complex.exp (beta f*(a:ℂ)/2)^2 = inputZ f a := by
      rw [← Complex.exp_nat_mul]
      simp only [inputZ, if_neg ho]
      congr 1
      push_cast
      ring
    have hm : Complex.exp (-beta f*(a:ℂ)/2)^2 = (inputZ f a)⁻¹ := by
      rw [← Complex.exp_nat_mul]
      simp only [inputZ, if_neg ho, ← Complex.exp_neg]
      congr 1
      push_cast
      ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [incidentQ, incidentVector, if_neg ho, vecMulVec_apply, hk,
        Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.smul_apply, smul_eq_mul, mul_one]
    all_goals symm
    · calc
        _ = Complex.sqrt (kappa f 0)^2 * Complex.exp (-beta f*(a:ℂ)/2)^2 := by ring
        _ = _ := by rw [sqrt_square, hm]
    · calc
        _ = Complex.sqrt (kappa f 0)^2 *
            (Complex.exp (-beta f*(a:ℂ)/2)*Complex.exp (beta f*(a:ℂ)/2)) := by ring
        _ = _ := by rw [sqrt_square, he]; ring
    · calc
        _ = Complex.sqrt (kappa f 0)^2 *
            (Complex.exp (-beta f*(a:ℂ)/2)*Complex.exp (beta f*(a:ℂ)/2)) := by ring
        _ = _ := by rw [sqrt_square, he]; ring
    · calc
        _ = Complex.sqrt (kappa f 0)^2 * Complex.exp (beta f*(a:ℂ)/2)^2 := by ring
        _ = _ := by rw [sqrt_square, hp]

/-- Smoothness is on the real lift; the vector need not descend to the circle. -/
theorem incidentVector_smooth (f : Flux) : ContDiff ℝ ∞ (incidentVector f) := by
  have hcast : ContDiff ℝ ∞ (fun a : ℝ => (a:ℂ)) := Complex.ofRealCLM.contDiff
  apply contDiff_pi.mpr
  intro i
  by_cases ho : Odd f.q
  · fin_cases i
    · simpa [incidentVector,ho] using (by fun_prop : ContDiff ℝ ∞
        (fun a : ℝ => (Complex.sqrt (zOdd f))⁻¹*(Real.cos (a/2):ℂ)))
    · simpa [incidentVector,ho] using (by fun_prop : ContDiff ℝ ∞
        (fun a : ℝ => Complex.sqrt (zOdd f)*(Real.sin (a/2):ℂ)))
  · fin_cases i
    · simpa [incidentVector,ho] using (by fun_prop : ContDiff ℝ ∞
        (fun a : ℝ => Complex.sqrt (kappa f 0)*Complex.exp (-beta f*(a:ℂ)/2)))
    · simpa [incidentVector,ho] using (by fun_prop : ContDiff ℝ ∞
        (fun a : ℝ => Complex.sqrt (kappa f 0)*Complex.exp (beta f*(a:ℂ)/2)))

/-- After one turn both displayed half-angle vectors change sign. -/
theorem incidentVector_full_turn (f : Flux) (a : ℝ) :
    incidentVector f (a+2*Real.pi) = -incidentVector f a := by
  by_cases ho : Odd f.q
  · ext i
    fin_cases i <;>
      simp [incidentVector, ho, show (a+2*Real.pi)/2=a/2+Real.pi by ring,
        Real.cos_add_pi, Real.sin_add_pi]
  · have he : Even f.q := (Nat.even_or_odd f.q).resolve_right ho
    have hp : Complex.exp (beta f*(Real.pi:ℂ)) = -1 := by
      rcases central_beta_values f he with h | h
      · simpa [h, mul_comm] using Complex.exp_pi_mul_I
      · rw [h, neg_mul, Complex.exp_neg]
        simpa [mul_comm] using congrArg (fun z : ℂ => z⁻¹) Complex.exp_pi_mul_I
    have hm : Complex.exp (-beta f*(Real.pi:ℂ)) = -1 := by
      rw [neg_mul, Complex.exp_neg, hp]
      norm_num
    have hplus : beta f*((a+2*Real.pi:ℝ):ℂ)/2 =
        beta f*(a:ℂ)/2+beta f*(Real.pi:ℂ) := by push_cast; ring
    have hminus : -beta f*((a+2*Real.pi:ℝ):ℂ)/2 =
        -beta f*(a:ℂ)/2+-beta f*(Real.pi:ℂ) := by push_cast; ring
    ext i
    fin_cases i <;>
      simp only [incidentVector, if_neg ho, Pi.neg_apply,
        Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · rw [hminus, Complex.exp_add, hm, mul_neg_one, mul_neg]
    · rw [hplus, Complex.exp_add, hp, mul_neg_one, mul_neg]

/-- The Euclidean unit-norm statement follows directly from Q=f fᵀ and
the already established operator norm of Q. -/
theorem incidentVector_unit (f : Flux) (a : ℝ) :
    ∑ i, ‖incidentVector f a i‖^2 = 1 := by
  have h := outer_norm_sq (incidentVector f a) (incidentVector f a)
  rw [← incidentVector_square, (incident_norm_rank f a).1] at h
  have hn : 0 ≤ ∑ i, ‖incidentVector f a i‖^2 := Finset.sum_nonneg (by intros; positivity)
  nlinarith

theorem incidentVector_euclidean_norm (f : Flux) (a : ℝ) :
    ‖(WithLp.toLp 2 (incidentVector f a) : EuclideanSpace ℂ (Fin 2))‖=1 := by
  have hs : ‖(WithLp.toLp 2 (incidentVector f a) : EuclideanSpace ℂ (Fin 2))‖^2=1 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact incidentVector_unit f a
  nlinarith [norm_nonneg (WithLp.toLp 2 (incidentVector f a) : EuclideanSpace ℂ (Fin 2))]

/-- The even half-angle formula in the printed χ convention. -/
theorem incidentVector_even (f : Flux) (he : Even f.q) (a : ℝ) :
    incidentVector f a =
      ![Complex.sqrt (kappa f a)*Complex.exp (Complex.I*(chi f:ℂ)*a/2),
        Complex.sqrt (kappa f a)*Complex.exp (-Complex.I*(chi f:ℂ)*a/2)] := by
  have ho : ¬Odd f.q := Nat.not_odd_iff_even.mpr he
  have hc := central_beta_chi_even f he
  have hb : beta f = -Complex.I*(chi f:ℂ) := by
    rw [hc]
    simp [← mul_assoc, Complex.I_sq]
  have hk : kappa f 0 = kappa f a := by simp [kappa, ho]
  simp only [incidentVector, if_neg ho, hk, hb, neg_mul, neg_neg]

/-- The fixed square roots have precisely the moduli specified in the
two parity formulas of the regular-coordinate discussion. -/
theorem incident_square_root_norms (f : Flux) :
    ‖Complex.sqrt (zOdd f)‖=1 ∧
    (Even f.q → ‖Complex.sqrt (kappa f 0)‖=1/Real.sqrt 2) := by
  have hz : ‖zOdd f‖=1 := by
    simp [zOdd,norm_zpow,(omega_primitive f).norm'_eq_one f.q_pos.ne']
  have hs := congrArg norm (sqrt_square (zOdd f))
  rw [norm_pow,hz] at hs
  refine ⟨by nlinarith [norm_nonneg (Complex.sqrt (zOdd f))],?_⟩
  intro he
  have ho : ¬Odd f.q := Nat.not_odd_iff_even.mpr he
  have hk : ‖kappa f 0‖=1/2 := by simp [kappa,ho,norm_div,norm_mul,beta,norm_pow]
  have hsk := congrArg norm (sqrt_square (kappa f 0))
  rw [norm_pow,hk] at hsk
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : (0:ℝ)≤1/Real.sqrt 2)).mp
  rw [hsk,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  norm_num

/-- The empty open product at period one gives J≡1, so every chosen
inverse satisfying the level equation is exactly C=x. -/
theorem period_one_inverse (f : Flux) (hq : f.q=1) (C : ℂ → ℝ → ℂ)
    (x : ℂ) (a : ℝ) (he : x=C x a*centralJ f (C x a) a) : C x a=x := by
  have ho : Odd f.q := by rw [hq]; decide
  have hz : zOdd f=1 := by simp [zOdd,hq]
  have hj (c : ℂ) : centralJ f c a=1 := by
    have hs : (Real.cos (a/2):ℂ)^2+(Real.sin (a/2):ℂ)^2=1 := by
      exact_mod_cast (Real.cos_sq_add_sin_sq (a/2))
    simpa [centralJ,regularOpen,hq,ordered,incidentQ,ho,hz,
      Matrix.trace,Fin.sum_univ_two] using hs
  simpa [hj] using he.symm

/-- Odd-channel diagonal continuations: at 0 and π respectively the
nonzero entry is the printed resolved coordinate ϖ. -/
theorem odd_channel_values (f : Flux) (ho : Odd f.q) (C : ℂ) (hC : C ≠ 0) :
    ((4*C/f.q) • incidentQ f 0) 0 0 = (4*C/f.q)*(zOdd f)⁻¹ ∧
    ((4*C/f.q) • incidentQ f Real.pi) 1 1 = (4*C/f.q)*zOdd f ∧
    ((4*C/f.q) • incidentQ f 0) 0 0 ≠ 0 ∧
    ((4*C/f.q) • incidentQ f Real.pi) 1 1 ≠ 0 := by
  have hz : zOdd f ≠ 0 := zpow_ne_zero _ (omega_ne_zero f)
  have hq : (f.q:ℂ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  simp [incidentQ, ho, hC, hz, hq]

/-- The reciprocal frozen trace, obtained by contracting the printed
uncut product and dividing by κ away from the one-channel states. -/
theorem frozen_trace (f : Flux) (a : ℝ) (hk : kappa f a ≠ 0) :
    (regularOpen f 0 a * (!![(inputZ f a)⁻¹,1;1,inputZ f a] : Mat₂ ℂ)).trace =
      (kappa f a)⁻¹ := by
  have hj := centralJ_zero f a
  rw [centralJ, (incidentQ_regular f a hk).2, Matrix.mul_smul, Matrix.trace_smul] at hj
  apply (mul_left_cancel₀ hk)
  rw [mul_inv_cancel₀ hk]
  simpa [mul_comm] using hj

end HarperSquare.LayerSteps
