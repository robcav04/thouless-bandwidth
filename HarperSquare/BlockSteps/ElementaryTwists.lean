import HarperSquare.BlockSteps.TwistedDeterminant
import HarperSquare.RowProofs.Magnetic

/-! Proposition 2.1's elementary-hop twists multiply the whole-period
wraps by their q-th powers. The diagonal change below implements that
statement for the axial matrix used in Core. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexConjugate
open Matrix Polynomial
namespace HarperSquare.BlockSteps

theorem star_intertwine {n : ℕ} (A B F : Matrix (Fin n) (Fin n) ℂ)
    (hA : star A*A = 1) (hB : B*star B = 1) (h : A*F = F*B) :
    star A*F = F*star B := by
  calc
    _ = star A*F*(B*star B) := by rw [hB,mul_one]
    _ = star A*(F*B)*star B := by simp only [mul_assoc]
    _ = star A*(A*F)*star B := by rw [← h]
    _ = _ := by rw [← mul_assoc,hA,one_mul]

theorem scalar_unitary_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A*star A = 1) (c : ℂ) (hc : star c*c = 1) :
    (c • A)*star (c • A) = 1 := by
  simp only [star_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hA]
  rw [hc,one_smul]

theorem elementary_twists_block (f : Flux) (a b : ℝ) (E : ℂ) :
    (Hblock f a b).charpoly.eval E =
      (twistedPencil E (phase (a/f.q)) (phase b) (blockU f 0) (blockV f 0)).det := by
  let z := phase (a/f.q)
  let w := phase b
  let F : Block f := diagonal (fun j => z^j.val)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hq : (f.q:ℝ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have hzq : z^f.q = phase a := by
    rw [← energy_phase_nat_mul]
    congr 1
    exact mul_div_cancel₀ a hq
  have hF : F.det ≠ 0 := by
    dsimp only [F]
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ hz)
  have hphase0 : phase 0 = 1 := by simp [phase]
  have hU : blockU f a*F = F*(z • blockU f 0) := by
    ext i j
    simp only [F,mul_diagonal,Matrix.mul_smul,Matrix.smul_apply,diagonal_mul,smul_eq_mul]
    by_cases hj : j.val = (i.val+1)%f.q
    · by_cases hi : i.val+1 = f.q
      · have hj0 : j.val = 0 := by rw [hi,Nat.mod_self] at hj; exact hj
        simp only [blockU,hj,ite_true,hi,hj0,Nat.mod_self,pow_zero,mul_one,hphase0]
        change phase a = z^i.val*z
        rw [← pow_succ,hi,hzq]
      · have hlt : i.val+1 < f.q := by have := i.isLt; omega
        have hji : j.val = i.val+1 := by simpa [Nat.mod_eq_of_lt hlt] using hj
        simp [blockU,hj,hi,hji,Nat.mod_eq_of_lt hlt,pow_succ,hphase0]
    · simp [blockU,hj]
  have hV : blockV f b*F = F*(w • blockV f 0) := by
    rw [blockV_clock,blockV_clock]
    simp only [phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [F,northClock,Matrix.smul_apply,w,phase]
      <;> ring
    · simp [F,northClock,hij]
  have hzu : star z*z = 1 := by
    rw [Complex.star_def,phase_conj]
    exact inv_mul_cancel₀ hz
  have hwu : star w*w = 1 := by
    rw [Complex.star_def,phase_conj]
    exact inv_mul_cancel₀ hw
  have hUs := star_intertwine _ _ F (RowProofs.physical_u_unitary f a)
    (scalar_unitary_right _ (mul_eq_one_comm.mp (RowProofs.physical_u_unitary f 0)) z hzu) hU
  have hVs := star_intertwine _ _ F (RowProofs.physical_v_unitary f b)
    (scalar_unitary_right _ (mul_eq_one_comm.mp (RowProofs.physical_v_unitary f 0)) w hwu) hV
  have hH : Hblock f a b*F = F*(z • blockU f 0 + z⁻¹ • star (blockU f 0) +
      w • blockV f 0 + w⁻¹ • star (blockV f 0)) := by
    have hsz : star z = z⁻¹ := by exact phase_conj _
    have hsw : star w = w⁻¹ := by exact phase_conj _
    simp only [star_smul,hsz,hsw] at hUs hVs
    change (blockU f a + blockV f b + star (blockU f a) + star (blockV f b))*F = _
    simp only [add_mul,hU,hV,hUs,hVs,mul_add]
    abel
  have hpencil : (E • (1 : Block f)-Hblock f a b)*F =
      F*twistedPencil E z w (blockU f 0) (blockV f 0) := by
    rw [twistedPencil,sub_mul,hH,mul_sub,Matrix.smul_mul,one_mul,
      Matrix.mul_smul,mul_one]
  have hd := congrArg Matrix.det hpencil
  rw [det_mul,det_mul] at hd
  have he : (E • (1 : Block f)-Hblock f a b).det =
      (twistedPencil E z w (blockU f 0) (blockV f 0)).det := by
    apply mul_right_cancel₀ hF
    rw [hd,mul_comm]
  simpa only [eval_charpoly,scalar_apply,← smul_one_eq_diagonal] using he

end HarperSquare.BlockSteps
