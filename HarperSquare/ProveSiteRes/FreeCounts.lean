import HarperSquare.ProveSiteRes.FourierMoments
import HarperSquare.ProveSiteRes.TorusCover

noncomputable section
open scoped Topology ENNReal ComplexConjugate LaurentPolynomial
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.ProveSiteRes

theorem phase_binomial_expansion (d : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (z+z⁻¹)^d = ∑ k ∈ Finset.range (d+1),
      (d.choose k:ℂ)*z^((k:ℤ)-((d-k:ℕ):ℤ)) := by
  rw [add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  rw [zpow_sub₀ hz]
  simp only [zpow_natCast,div_eq_mul_inv,inv_pow]
  ring

theorem two_cosine_power_mean (d : ℕ) :
    (∫ a : ℝ, ((2*Real.cos a:ℝ):ℂ)^d ∂angleLaw) =
      ∑ k ∈ Finset.range (d+1), (d.choose k:ℂ)*
        (if (k:ℤ)-((d-k:ℕ):ℤ) = 0 then 1 else 0) := by
  have he (a : ℝ) : ((2*Real.cos a:ℝ):ℂ)^d =
      ∑ k ∈ Finset.range (d+1), (d.choose k:ℂ)*phase a^((k:ℤ)-((d-k:ℕ):ℤ)) := by
    simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [← phase_pair]
    exact phase_binomial_expansion d _ (by exact Complex.exp_ne_zero _)
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k hk
    rw [integral_const_mul,angle_character]
  · intro k hk
    apply angle_continuous_integrable
    unfold phase
    exact continuous_const.mul (((Complex.continuous_ofReal.mul_const Complex.I).cexp).zpow₀ _
      (fun a => Or.inl (Complex.exp_ne_zero _)))

theorem two_cosine_even_mean (n : ℕ) :
    (∫ a : ℝ, ((2*Real.cos a:ℝ):ℂ)^(2*n) ∂angleLaw) = ((2*n).choose n:ℂ) := by
  rw [two_cosine_power_mean]
  rw [Finset.sum_eq_single n]
  · have he : (n:ℤ)-((2*n-n:ℕ):ℤ) = 0 := by omega
    simp [he]
  · intro k hk hkn
    have he : (k:ℤ)-((2*n-k:ℕ):ℤ) ≠ 0 := by
      have hk' := Finset.mem_range.mp hk
      omega
    simp [he]
  · intro hn
    exact False.elim (hn (Finset.mem_range.mpr (by omega)))

theorem two_cosine_odd_mean (n : ℕ) :
    (∫ a : ℝ, ((2*Real.cos a:ℝ):ℂ)^(2*n+1) ∂angleLaw) = 0 := by
  rw [two_cosine_power_mean]
  apply Finset.sum_eq_zero
  intro k hk
  have he : (k:ℤ)-((2*n+1-k:ℕ):ℤ) ≠ 0 := by
    have hk' := Finset.mem_range.mp hk
    omega
  simp [he]

/-- §2 (2.3): a closed free-square walk has equal numbers of each
opposite pair of rotated steps. Fourier orthogonality gives the two
central binomial coefficients, and odd returns vanish. -/
theorem free_moments (d : ℕ) :
    (∫ s : ℝ, (s:ℂ)^d ∂freeLaw) = (returnCount d:ℂ) := by
  rw [free_law_rotated,integral_map (by fun_prop) (by fun_prop)]
  have he (p : ℝ × ℝ) : ((4*Real.cos p.1*Real.cos p.2:ℝ):ℂ)^d =
      ((2*Real.cos p.1:ℝ):ℂ)^d*((2*Real.cos p.2:ℝ):ℂ)^d := by
    rw [← mul_pow]
    congr 1
    push_cast
    ring
  simp_rw [he]
  change (∫ p : ℝ × ℝ, ((2*Real.cos p.1:ℝ):ℂ)^d*((2*Real.cos p.2:ℝ):ℂ)^d
    ∂angleLaw.prod angleLaw) = _
  rw [integral_prod_mul (fun a : ℝ => ((2*Real.cos a:ℝ):ℂ)^d) (fun a : ℝ => ((2*Real.cos a:ℝ):ℂ)^d)]
  rcases Nat.even_or_odd d with hd | hd
  · obtain ⟨n,hn⟩ := hd
    have he : d = 2*n := by omega
    rw [he,two_cosine_even_mean]
    have hev : Even (2*n) := ⟨n,by omega⟩
    simp only [returnCount,if_pos hev,Nat.mul_div_cancel_left _ (by decide : (0:ℕ)<2),Nat.cast_pow]
    ring
  · obtain ⟨n,hn⟩ := hd
    have he : d = 2*n+1 := by omega
    rw [he,two_cosine_odd_mean]
    have hne : ¬Even (2*n+1) := Nat.not_even_iff_odd.mpr ⟨n,rfl⟩
    simp [returnCount,hne]

end HarperSquare.ProveSiteRes


