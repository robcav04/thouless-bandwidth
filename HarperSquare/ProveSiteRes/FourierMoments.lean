import HarperSquare.ProveSiteRes.Composition
import HarperSquare.EnergyOperator

noncomputable section
open scoped Topology ENNReal ComplexConjugate LaurentPolynomial
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.ProveSiteRes

theorem angle_continuous_integrable (F : ℝ → ℂ) (hF : Continuous F) :
    Integrable F angleLaw := by
  unfold angleLaw
  apply Integrable.smul_measure
  · exact (hF.intervalIntegrable (μ := volume) 0 (2*Real.pi)).1
  · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'

theorem angle_character (n : ℤ) :
    (∫ a : ℝ, phase a^n ∂angleLaw) = if n = 0 then 1 else 0 := by
  rw [angle_integral]
  simp_rw [LayerProofs.phase_zpow]
  rw [LayerProofs.character_integral]
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  split_ifs
  · field_simp [hpi]
  · simp

def laurentPhase (r : LaurentPolynomial ℂ) (a : ℝ) : ℂ :=
  LaurentPolynomial.eval₂ (RingHom.id ℂ) (energyPhaseUnit a) r

theorem laurent_phase_monomial (c : ℂ) (n : ℤ) (a : ℝ) :
    laurentPhase (LaurentPolynomial.C c*LaurentPolynomial.T n) a = c*phase a^n := by
  simp only [laurentPhase,LaurentPolynomial.eval₂_C_mul_T,RingHom.id_apply,
    Units.val_zpow_eq_zpow_val,energyPhaseUnit]
  rfl

theorem laurent_phase_continuous (r : LaurentPolynomial ℂ) : Continuous (laurentPhase r) := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have he : laurentPhase (p+q) = laurentPhase p+laurentPhase q := by
      funext a
      exact map_add _ _ _
    rw [he]
    exact hp.add hq
  | C_mul_T n c =>
    have he : laurentPhase (LaurentPolynomial.C c*LaurentPolynomial.T n) =
        fun a : ℝ => c*phase a^n := funext (laurent_phase_monomial c n)
    rw [he]
    unfold phase
    exact continuous_const.mul (((Complex.continuous_ofReal.mul_const Complex.I).cexp).zpow₀ n
      (fun a => Or.inl (Complex.exp_ne_zero _)))

theorem laurent_phase_mean (r : LaurentPolynomial ℂ) :
    (∫ a : ℝ, laurentPhase r a ∂angleLaw) = r.coeff 0 := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have he (a : ℝ) : laurentPhase (p+q) a = laurentPhase p a+laurentPhase q a := map_add _ _ _
    simp_rw [he]
    rw [integral_add (angle_continuous_integrable _ (laurent_phase_continuous p))
      (angle_continuous_integrable _ (laurent_phase_continuous q)),hp,hq]
    rfl
  | C_mul_T n c =>
    simp_rw [laurent_phase_monomial]
    rw [integral_const_mul,angle_character,← LaurentPolynomial.single_eq_C_mul_T]
    by_cases hn : n = 0 <;> simp [hn, -LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

theorem energy_phase_monomial (r : LaurentPolynomial ℂ) (n : ℤ) (a b : ℝ) :
    energyPhaseEval a b (LaurentPolynomial.C r*LaurentPolynomial.T n) =
      laurentPhase r a*phase b^n := by
  simp only [energyPhaseEval,LaurentPolynomial.eval₂_C_mul_T,laurentPhase,
    Units.val_zpow_eq_zpow_val,energyPhaseUnit]
  rfl

theorem energy_phase_north_continuous (r : EnergyLaurent) (a : ℝ) :
    Continuous (fun b : ℝ => energyPhaseEval a b r) := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | C_mul_T n c =>
    simp only [energy_phase_monomial]
    unfold phase
    exact continuous_const.mul (((Complex.continuous_ofReal.mul_const Complex.I).cexp).zpow₀ n
      (fun a => Or.inl (Complex.exp_ne_zero _)))

theorem energy_phase_north_mean (r : EnergyLaurent) (a : ℝ) :
    (∫ b : ℝ, energyPhaseEval a b r ∂angleLaw) = laurentPhase (r.coeff 0) a := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    rw [integral_add (angle_continuous_integrable _ (energy_phase_north_continuous p a))
      (angle_continuous_integrable _ (energy_phase_north_continuous q a)),hp,hq]
    change laurentPhase (p.coeff 0) a+laurentPhase (q.coeff 0) a =
      laurentPhase (p.coeff 0+q.coeff 0) a
    exact (map_add (LaurentPolynomial.eval₂ (RingHom.id ℂ) (energyPhaseUnit a)) _ _).symm
  | C_mul_T n c =>
    simp_rw [energy_phase_monomial]
    rw [integral_const_mul,angle_character,← LaurentPolynomial.single_eq_C_mul_T]
    by_cases hn : n = 0 <;> simp [hn, -LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,Finsupp.single_apply,laurentPhase]

/-- A.1 Step 1 and §2: averaging the two Fourier angles selects the
constant lattice coefficient, hence the origin return amplitude. -/
theorem energy_phase_mean (r : EnergyLaurent) :
    (∫ a : ℝ, (∫ b : ℝ, energyPhaseEval a b r ∂angleLaw) ∂angleLaw) = (r.coeff 0).coeff 0 := by
  simp_rw [energy_phase_north_mean]
  exact laurent_phase_mean _

end HarperSquare.ProveSiteRes

