import HarperSquare.BlockSteps.DeterminantExpansion

/-! Proposition 2.1: average the two elementary twist rotations.
Primitive-root invariance kills precisely the non-period windings. -/
noncomputable section
open Finset
namespace HarperSquare.BlockSteps

def windingFilter (f : Flux) (n : ℤ) : ℂ :=
  (f.q:ℂ)⁻¹ * ∑ j ∈ range f.q, (omega f ^ n)^j

theorem windingFilter_eq (f : Flux) (n : ℤ) :
    windingFilter f n = if (f.q:ℤ) ∣ n then 1 else 0 := by
  have hq : (f.q:ℂ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have hperiod : (omega f ^ n)^f.q = 1 := by
    rw [← zpow_natCast,← zpow_mul, mul_comm n, zpow_mul,
      zpow_natCast,(omega_primitive f).pow_eq_one,one_zpow]
  by_cases hn : (f.q:ℤ) ∣ n
  · have hw := (omega_primitive f).zpow_eq_one_iff_dvd n |>.mpr hn
    simp [windingFilter,hn,hw,hq]
  · have hw : omega f ^ n ≠ 1 :=
      fun hh => hn ((omega_primitive f).zpow_eq_one_iff_dvd n |>.mp hh)
    have hsum : (∑ j ∈ range f.q, (omega f ^ n)^j) = 0 := by
      have hh := geom_sum_mul (omega f ^ n) f.q
      rw [hperiod,sub_self] at hh
      exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hw)
    simp [windingFilter,hn,hsum]

theorem twist_monomial_average (f : Flux) (z w : ℂ) (a b : ℤ) :
    (f.q:ℂ)⁻¹*(f.q:ℂ)⁻¹ *
      (∑ j ∈ range f.q, ∑ k ∈ range f.q,
        (omega f^j*z)^a * (omega f^k*w)^b) =
      z^a*w^b*windingFilter f a*windingFilter f b := by
  have hpow (n : ℤ) (j : ℕ) : (omega f^j)^n = (omega f^n)^j := by
    rw [← zpow_natCast,← zpow_mul,← zpow_natCast,← zpow_mul]
    congr 1
    ring
  simp_rw [mul_zpow,hpow]
  have hs : (∑ j ∈ range f.q, ∑ k ∈ range f.q,
      ((omega f^a)^j*z^a)*((omega f^b)^k*w^b)) =
      ((∑ j ∈ range f.q, (omega f^a)^j) *
        (∑ k ∈ range f.q, (omega f^b)^k))*(z^a*w^b) := by
    simp only [Finset.sum_mul,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring
  rw [hs,windingFilter,windingFilter]
  ring

/-- Rotation invariance filters the oriented expansion before any
coincident matrix entries are combined. -/
theorem invariant_expansion_filter {ι : Type*} [Fintype ι]
    (f : Flux) (a b : ι → ℤ) (c : ι → ℂ) (z w : ℂ)
    (hinv : ∀ j k : ℕ,
      (∑ i, c i*(omega f^j*z)^(a i)*(omega f^k*w)^(b i)) =
        ∑ i, c i*z^(a i)*w^(b i)) :
    (∑ i, c i*z^(a i)*w^(b i)) =
      ∑ i, c i*z^(a i)*w^(b i)*windingFilter f (a i)*windingFilter f (b i) := by
  have hq : (f.q:ℂ) ≠ 0 := by exact_mod_cast f.q_pos.ne'
  have hcomm (F : ℕ → ℕ → ι → ℂ) :
      (∑ j ∈ range f.q, ∑ k ∈ range f.q, ∑ i, F j k i) =
        ∑ i, ∑ j ∈ range f.q, ∑ k ∈ range f.q, F j k i := by
    calc
      _ = ∑ j ∈ range f.q, ∑ i, ∑ k ∈ range f.q, F j k i :=
        sum_congr rfl (fun j _ => sum_comm)
      _ = _ := sum_comm
  calc
    _ = (f.q:ℂ)⁻¹*(f.q:ℂ)⁻¹ * (∑ j ∈ range f.q, ∑ k ∈ range f.q,
        ∑ i, c i*(omega f^j*z)^(a i)*(omega f^k*w)^(b i)) := by
      simp_rw [hinv]
      simp only [sum_const,card_range,nsmul_eq_mul]
      field_simp [hq]
      <;> ring
    _ = ∑ i, c i*((f.q:ℂ)⁻¹*(f.q:ℂ)⁻¹ *
        (∑ j ∈ range f.q, ∑ k ∈ range f.q,
          (omega f^j*z)^(a i)*(omega f^k*w)^(b i))) := by
      simp only [Finset.mul_sum]
      rw [hcomm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp_rw [twist_monomial_average]
      apply sum_congr rfl
      intro i _
      ring

end HarperSquare.BlockSteps

