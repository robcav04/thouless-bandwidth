import HarperSquare.ProveWalk.VietaArea

/-! Logarithmic area of the two half-steps and wrap restoration in
Proposition 6.2, Step 3. These identities precede the root sums. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma areaCoefficient_self (a : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ) :
    areaCoefficient a a p = 0 := by
  unfold areaCoefficient
  rw [mul_comm (fderiv ℂ a p (0,1)) (fderiv ℂ a p (1,0)), sub_self, zero_div]

lemma areaCoefficient_inv_right (a b : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (hb : DifferentiableAt ℂ b p) (ha0 : a p ≠ 0) (hb0 : b p ≠ 0) :
    areaCoefficient a (fun s => (b s)⁻¹) p = -areaCoefficient a b p := by
  have hinv := (hasFDerivAt_inv hb0).comp p hb.hasFDerivAt
  change HasFDerivAt (fun s => (b s)⁻¹) _ p at hinv
  unfold areaCoefficient
  rw [hinv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  field_simp [ha0, hb0]
  <;> ring

/-- At a backward zero, Q' = b*eta*Q gives one root's first-half increment. -/
lemma first_halfstep_area (η b Q : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (hη : DifferentiableAt ℂ η p) (hb : DifferentiableAt ℂ b p)
    (hQ : DifferentiableAt ℂ Q p) (hη0 : η p ≠ 0) (hb0 : b p ≠ 0) (hQ0 : Q p ≠ 0) :
    areaCoefficient η (fun s => b s*η s*Q s) p-areaCoefficient η Q p =
      areaCoefficient η b p := by
  rw [areaCoefficient_mul_right η (fun s => b s*η s) Q p
    (hb.mul hη) hQ hη0 (mul_ne_zero hb0 hη0) hQ0,
    areaCoefficient_mul_right η b η p hb hη hη0 hb0 hη0,
    areaCoefficient_self]
  ring

/-- At a forward zero, P' = eta/b*P gives the negative second-half increment. -/
lemma second_halfstep_area (η b P : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (hη : DifferentiableAt ℂ η p) (hb : DifferentiableAt ℂ b p)
    (hP : DifferentiableAt ℂ P p) (hη0 : η p ≠ 0) (hb0 : b p ≠ 0) (hP0 : P p ≠ 0) :
    areaCoefficient η (fun s => η s/b s*P s) p-areaCoefficient η P p =
      -areaCoefficient η b p := by
  have hinv := (hasFDerivAt_inv hb0).comp p hb.hasFDerivAt
  change HasFDerivAt (fun s => (b s)⁻¹) _ p at hinv
  simp only [div_eq_mul_inv]
  rw [areaCoefficient_mul_right η (fun s => η s*(b s)⁻¹) P p
    (hη.mul hinv.differentiableAt) hP hη0 (mul_ne_zero hη0 (inv_ne_zero hb0)) hP0,
    areaCoefficient_mul_right η η (fun s => (b s)⁻¹) p
      hη hinv.differentiableAt hη0 hη0 (inv_ne_zero hb0),
    areaCoefficient_self, areaCoefficient_inv_right η b p hb hη0 hb0]
  ring

lemma areaCoefficient_self_power (η : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ) (k : ℕ)
    (hη : DifferentiableAt ℂ η p) (hη0 : η p ≠ 0) :
    areaCoefficient η (fun s => η s^k) p = 0 := by
  rw [areaCoefficient_skew, areaCoefficient_power_left η η p hη hη0 hη0 k,
    areaCoefficient_self, mul_zero, neg_zero]

/-- Restoring Lambda=b*eta^(1-n)*Q adds the final root-product area unit. -/
lemma restore_wrap_area (η b Q : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ) (k : ℕ)
    (hη : DifferentiableAt ℂ η p) (hb : DifferentiableAt ℂ b p)
    (hQ : DifferentiableAt ℂ Q p) (hη0 : η p ≠ 0) (hb0 : b p ≠ 0) (hQ0 : Q p ≠ 0) :
    areaCoefficient η (fun s => b s*Q s/η s^k) p-areaCoefficient η Q p =
      areaCoefficient η b p := by
  have hp := hη.hasFDerivAt.pow k
  have hinv := (hasFDerivAt_inv (pow_ne_zero k hη0)).comp p hp
  change HasFDerivAt (fun s => (η s^k)⁻¹) _ p at hinv
  simp only [div_eq_mul_inv]
  rw [areaCoefficient_mul_right η (fun s => b s*Q s) (fun s => (η s^k)⁻¹) p
    (hb.mul hQ) hinv.differentiableAt hη0 (mul_ne_zero hb0 hQ0)
      (inv_ne_zero (pow_ne_zero k hη0)),
    areaCoefficient_mul_right η b Q p hb hQ hη0 hb0 hQ0,
    areaCoefficient_inv_right η (fun s => η s^k) p hp.differentiableAt hη0 (pow_ne_zero k hη0),
    areaCoefficient_self_power η p k hη hη0]
  ring

end HarperSquare.ProveWalk
