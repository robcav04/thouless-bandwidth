import HarperSquare.ProveSiteRes.FreeCounts
import HarperSquare.ExampleProofs.Binomial

/-! Proposition 4.3: the two binomial choices must have the same
auxiliary-circle exponent. This is the printed constant-term count;
there is no slide parameter, response residue or beta integral. -/
noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.TransferSteps
open ProveSiteRes

/-- Orthogonality on the auxiliary circle is literal constant-term
extraction in a², including both equal binomial choices. -/
theorem balanced_circle (a b c e : ℂ) (d : ℕ) :
    (∫ α : ℝ, ((a*phase α^2+b)*(c/(phase α)^2+e))^d ∂angleLaw) =
      ∑ i∈Finset.range (d+1), (d.choose i:ℂ)^2*(a*c)^i*(b*e)^(d-i) := by
  have hterm (i j : ℕ) (α : ℝ) :
      ((a*phase α^2)^i*b^(d-i)*(d.choose i:ℂ))*
        ((c/phase α^2)^j*e^(d-j)*(d.choose j:ℂ)) =
      ((d.choose i:ℂ)*(d.choose j:ℂ)*b^(d-i)*e^(d-j)*a^i*c^j)*
        phase α^(2*(i:ℤ)-2*(j:ℤ)) := by
    have hz : phase α≠0 := Complex.exp_ne_zero _
    rw [zpow_sub₀ hz]
    simp only [zpow_mul,zpow_natCast,zpow_ofNat,div_pow,mul_pow,div_eq_mul_inv,inv_pow,← pow_mul,Nat.mul_comm]
    ring
  have hci (n : ℤ) : Continuous (fun α => phase α^n) := by
    unfold phase
    exact ((Complex.continuous_ofReal.mul_const Complex.I).cexp).zpow₀ n
      (fun α => Or.inl (Complex.exp_ne_zero _))
  have hmean (i j : ℕ) :
      (∫ α : ℝ, ((d.choose i:ℂ)*(d.choose j:ℂ)*b^(d-i)*e^(d-j)*a^i*c^j)*
        phase α^(2*(i:ℤ)-2*(j:ℤ)) ∂angleLaw) =
      if i=j then (d.choose i:ℂ)*(d.choose j:ℂ)*b^(d-i)*e^(d-j)*a^i*c^j else 0 := by
    rw [integral_const_mul,angle_character]
    by_cases hij : i=j
    · subst j; simp
    · have hn : 2*(i:ℤ)-2*(j:ℤ)≠0 := by omega
      simp [hij,hn]
  simp_rw [mul_pow,add_pow,Finset.sum_mul,Finset.mul_sum,hterm]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · simp_rw [hmean]
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j hj hji; simp [Ne.symm hji]
      · exact fun hn => (hn hi).elim
    · intro j hj
      exact angle_continuous_integrable _ (continuous_const.mul (hci _))
  · intro i hi
    apply integrable_finsetSum
    intro j hj
    exact angle_continuous_integrable _ (continuous_const.mul (hci _))

/-- The printed factorization (a²-w)(1-a⁻²w⁻¹), followed by the
equal-choice count, as a Laurent polynomial in the physical w. -/
theorem direct_constant_term (w : ℂ) (hw : w≠0) (d : ℕ) :
    CT ((RatFunc.X^2+RatFunc.X⁻¹^2-RatFunc.C w-RatFunc.C w⁻¹)^d) =
      (-1:ℂ)^d*∑ i∈Finset.range (d+1), (d.choose i:ℂ)^2*w^((d:ℤ)-2*(i:ℤ)) := by
  have hfac : RatFunc.X^2+RatFunc.X⁻¹^2-RatFunc.C w-RatFunc.C w⁻¹ =
      (RatFunc.C 1*RatFunc.X^2+RatFunc.C (-w))*
        (RatFunc.C (-w⁻¹)/RatFunc.X^2+RatFunc.C 1) := by
    have hx : (RatFunc.X : RatFunc ℂ)≠0 := RatFunc.X_ne_zero
    simp only [map_one,map_neg,map_inv₀]
    field_simp [hx,show RatFunc.C w≠0 by simpa using hw]
    <;> ring
  rw [hfac,ExampleProofs.CT_balanced_binomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hid : i≤d := by have := Finset.mem_range.mp hi; omega
  have he : w^((d:ℤ)-2*(i:ℤ))=w^(d-i)*(w⁻¹)^i := by
    rw [show (d:ℤ)-2*(i:ℤ)=((d-i:ℕ):ℤ)-(i:ℤ) by omega,zpow_sub₀ hw]
    simp [div_eq_mul_inv,inv_pow]
  simp only [one_mul,mul_one,he]
  rw [show (-w⁻¹)^i=(-1:ℂ)^i*(w⁻¹)^i from neg_pow _ _,
    show (-w)^(d-i)=(-1:ℂ)^(d-i)*w^(d-i) from neg_pow _ _]
  have hs : (-1:ℂ)^i*(-1:ℂ)^(d-i)=(-1:ℂ)^d := by rw [← pow_add,Nat.add_sub_of_le hid]
  calc
    _ = ((-1:ℂ)^i*(-1:ℂ)^(d-i))*((d.choose i:ℂ)^2*w^(d-i)*(w⁻¹)^i) := by ring
    _ = _ := by rw [hs]; ring

/-- Averaging on the auxiliary circle is exactly the constant Laurent
coefficient used in the printed proof. -/
theorem circle_constant_term (w : ℂ) (hw : w≠0) (d : ℕ) :
    (∫ α : ℝ, (phase α^2+(phase α)⁻¹^2-w-w⁻¹)^d ∂angleLaw) =
      (-1:ℂ)^d*∑ i∈Finset.range (d+1), (d.choose i:ℂ)^2*w^((d:ℤ)-2*(i:ℤ)) := by
  have hpoint (α : ℝ) : phase α^2+(phase α)⁻¹^2-w-w⁻¹ =
      (1*phase α^2+(-w))*((-w⁻¹)/phase α^2+1) := by
    have hz : phase α≠0 := Complex.exp_ne_zero _
    field_simp [hz,hw]
    <;> ring
  simp_rw [hpoint]
  rw [balanced_circle]
  have hct := direct_constant_term w hw d
  have hfac : RatFunc.X^2+RatFunc.X⁻¹^2-RatFunc.C w-RatFunc.C w⁻¹ =
      (RatFunc.C 1*RatFunc.X^2+RatFunc.C (-w))*
        (RatFunc.C (-w⁻¹)/RatFunc.X^2+RatFunc.C 1) := by
    simp only [map_one,map_neg,map_inv₀]
    field_simp [RatFunc.X_ne_zero,show RatFunc.C w≠0 by simpa using hw]
    <;> ring
  rwa [hfac,ExampleProofs.CT_balanced_binomial] at hct

/-- Proposition 4.3: 4^d times the coefficient in x is the explicit
finite Laurent polynomial in w=e^(-ik). -/
theorem half_power_average (k : ℝ) (d : ℕ) :
    (∫ α : ℝ, ((2*Real.cos (2*α)-2*Real.cos k:ℝ):ℂ)^d ∂angleLaw) =
      (-1:ℂ)^d*∑ i∈Finset.range (d+1), (d.choose i:ℂ)^2*
        (phase (-k))^((d:ℤ)-2*(i:ℤ)) := by
  have hpair (α : ℝ) : phase α^2+(phase α)⁻¹^2=((2*Real.cos (2*α):ℝ):ℂ) := by
    have he : phase (2*α)=phase α^2 := by
      rw [show 2*α=α+α by ring,phase_add,pow_two]
    simpa only [he,← inv_pow,Complex.ofReal_mul,Complex.ofReal_ofNat] using phase_pair (2*α)
  have hk : phase (-k)+(phase (-k))⁻¹=((2*Real.cos k:ℝ):ℂ) := by
    simpa only [Real.cos_neg,Complex.ofReal_mul,Complex.ofReal_ofNat] using phase_pair (-k)
  have he (α : ℝ) : ((2*Real.cos (2*α)-2*Real.cos k:ℝ):ℂ) =
      phase α^2+(phase α)⁻¹^2-phase (-k)-(phase (-k))⁻¹ := by
    rw [Complex.ofReal_sub]
    linear_combination -(hpair α)+hk
  simp_rw [he]
  exact circle_constant_term _ (Complex.exp_ne_zero _) d

/-- Selecting e^(iℓk)=w^(-ℓ) forces 2n-d=ℓ. -/
theorem half_power_fourier (d : ℕ) (ell : ℤ) :
    (∫ k : ℝ, phase (-(ell:ℝ)*k)*
      (∫ α : ℝ, ((2*Real.cos (2*α)-2*Real.cos k:ℝ):ℂ)^d ∂angleLaw) ∂angleLaw) =
      (-1:ℂ)^d*∑ i∈Finset.range (d+1), (d.choose i:ℂ)^2*
        (if 2*(i:ℤ)-(d:ℤ)=ell then 1 else 0) := by
  have hphase (i : ℕ) (k : ℝ) : phase (-(ell:ℝ)*k)*
      phase (-k)^((d:ℤ)-2*(i:ℤ)) = phase k^(2*(i:ℤ)-(d:ℤ)-ell) := by
    simp_rw [LayerProofs.phase_zpow]
    rw [← phase_add]
    congr 1
    push_cast
    ring
  have hterm (i : ℕ) (k : ℝ) : phase (-(ell:ℝ)*k)*
      ((-1:ℂ)^d*((d.choose i:ℂ)^2*phase (-k)^((d:ℤ)-2*(i:ℤ)))) =
      ((-1:ℂ)^d*(d.choose i:ℂ)^2)*phase k^(2*(i:ℤ)-(d:ℤ)-ell) := by
    calc
      _ = ((-1:ℂ)^d*(d.choose i:ℂ)^2)*
        (phase (-(ell:ℝ)*k)*phase (-k)^((d:ℤ)-2*(i:ℤ))) := by ring
      _ = _ := by rw [hphase]
  simp_rw [half_power_average,Finset.mul_sum,hterm]
  rw [integral_finsetSum]
  · simp only [integral_const_mul,angle_character,sub_eq_zero,mul_assoc]
  · intro i hi
    apply angle_continuous_integrable
    apply continuous_const.mul
    exact (by unfold phase; fun_prop : Continuous phase).zpow₀ _
      (fun k => Or.inl (Complex.exp_ne_zero _))

theorem squared_binomial_selection (d : ℕ) (ell : ℤ) :
    (∑ i∈Finset.range (d+1), (d.choose i:ℂ)^2*
      (if 2*(i:ℤ)-(d:ℤ)=ell then 1 else 0)) =
    if 0≤(d:ℤ)+ell ∧ (d:ℤ)+ell≤2*d ∧ Even ((d:ℤ)+ell) then
      (d.choose (((d:ℤ)+ell)/2).toNat:ℂ)^2 else 0 := by
  classical
  by_cases h : 0≤(d:ℤ)+ell ∧ (d:ℤ)+ell≤2*d ∧ Even ((d:ℤ)+ell)
  · rw [if_pos h]
    let n := (((d:ℤ)+ell)/2).toNat
    have hne : 2*(n:ℤ)=(d:ℤ)+ell := by
      obtain ⟨j,hj⟩ := h.2.2
      dsimp [n]
      omega
    have hnd : n≤d := by omega
    rw [Finset.sum_eq_single n]
    · simp only [show 2*(n:ℤ)-(d:ℤ)=ell by omega,ite_true,mul_one]
      rfl
    · intro i hi hin
      have hh : 2*(i:ℤ)-(d:ℤ)≠ell := by omega
      simp [hh]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    have hn : 2*(i:ℤ)-(d:ℤ)≠ell := by
      intro he
      apply h
      have hid : i≤d := by have := Finset.mem_range.mp hi; omega
      exact ⟨by omega,by omega,⟨(i:ℤ),by omega⟩⟩
    simp [hn]

end HarperSquare.TransferSteps
