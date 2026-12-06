import HarperSquare.Supplement
import HarperSquare.MeasureTools
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import HarperSquare.MainSteps.SignedSquareTools

noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare

lemma reference_even (x : ℝ) : M (-x) = M x := by
  simp [M, K, delta]

def gain (w : ℂ) : ℂ := (1+w)/(1-w)
def circleAverage {f : Flux} {x : ℝ} (Γ : RotationCircle f x) (h : ℂ → ℂ) : ℂ :=
  (2*Real.pi : ℂ)⁻¹ * ∫ v in (0:ℝ)..Γ.T, h (Γ.w v)

lemma RotationCircle.ne_one {f : Flux} {x : ℝ} (Γ : RotationCircle f x) (v : ℝ) :
    Γ.w v ≠ 1 := by
  intro h
  have := Γ.disk v
  simpa [h] using this

lemma RotationCircle.ne_neg_one {f : Flux} {x : ℝ} (Γ : RotationCircle f x) (v : ℝ) :
    Γ.w v ≠ -1 := by
  intro h
  have := Γ.disk v
  simpa [h] using this

lemma RotationCircle.continuous_gain {f : Flux} {x : ℝ} (Γ : RotationCircle f x) :
    Continuous (fun v => gain (Γ.w v)) := by
  exact (continuous_const.add Γ.continuous).div
    (continuous_const.sub Γ.continuous) (fun v => sub_ne_zero.mpr (Γ.ne_one v).symm)

lemma RotationCircle.continuous_reciprocal_gain {f : Flux} {x : ℝ}
    (Γ : RotationCircle f x) : Continuous (fun v => (1-Γ.w v)/(1+Γ.w v)) := by
  exact (continuous_const.sub Γ.continuous).div
    (continuous_const.add Γ.continuous) (fun v h => Γ.ne_neg_one v (by linear_combination h))

/-- Section 3, (3.6): take real parts of the stopped Cayley average. -/
lemma RotationCircle.real_height {f : Flux} {x : ℝ} (Γ : RotationCircle f x) :
    (2*Real.pi)⁻¹ * (∫ v in (0:ℝ)..Γ.T, (gain (Γ.w v)).re) = g f x := by
  have hi := intervalIntegral.intervalIntegral_re
    (Γ.continuous_gain.intervalIntegrable (μ := volume) (a := 0) (b := Γ.T))
  have hh := Γ.height
  have hc : (2*Real.pi:ℂ)⁻¹ = (((2*Real.pi)⁻¹:ℝ):ℂ) := by push_cast; rfl
  rw [hc] at hh
  have hhR := congrArg Complex.re hh
  change (∫ v in (0:ℝ)..Γ.T, (gain (Γ.w v)).re) =
    (∫ v in (0:ℝ)..Γ.T, gain (Γ.w v)).re at hi
  rw [hi]
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, gain] using hhR

/-- Section 3, proof of Theorem 1.3(i): on the imaginary diameter,
the stopped Poisson kernel is (1-y²)/(1+y²). -/
lemma gain_re_imaginary (w : ℂ) (hw : w.re = 0) :
    (gain w).re = (1-w.im^2)/(1+w.im^2) := by
  simp [gain, Complex.div_re, Complex.normSq_apply, hw]
  ring

lemma strict_reciprocal_integral (T : ℝ) (hT : 0 < T) (a : ℝ → ℝ)
    (ha : Continuous a) (hp : ∀ v, 0 < a v)
    (hv : ∃ u ∈ Icc 0 T, ∃ v ∈ Icc 0 T, a u ≠ a v) :
    T^2 < (∫ v in (0:ℝ)..T, a v) * (∫ v in (0:ℝ)..T, (a v)⁻¹) := by
  let I := ∫ v in (0:ℝ)..T, a v
  let J := ∫ v in (0:ℝ)..T, (a v)⁻¹
  have hJ : 0 < J := intervalIntegral.integral_pos hT
    (ha.inv₀ (fun v => (hp v).ne')).continuousOn
    (fun v _ => (inv_pos.mpr (hp v)).le) ⟨0, ⟨le_rfl, hT.le⟩, inv_pos.mpr (hp 0)⟩
  have he : ∃ v ∈ Icc 0 T, J*a v-T ≠ 0 := by
    obtain ⟨u, hu, v, hv, hne⟩ := hv
    by_cases h : J*a u-T = 0
    · refine ⟨v, hv, fun h' => hne ?_⟩
      nlinarith
    · exact ⟨u, hu, h⟩
  have hpos : 0 < ∫ v in (0:ℝ)..T, (J*a v-T)^2/a v := by
    apply intervalIntegral.integral_pos hT
      (((continuous_const.mul ha).sub continuous_const).pow 2 |>.div ha
        (fun v => (hp v).ne')).continuousOn
    · intro v _
      exact div_nonneg (sq_nonneg _) (hp v).le
    · obtain ⟨v, hv, hn⟩ := he
      exact ⟨v, hv, div_pos (sq_pos_of_ne_zero hn) (hp v)⟩
  have hi := ha.intervalIntegrable (μ := volume) (a := 0) (b := T)
  have hj := (ha.inv₀ (fun v => (hp v).ne')).intervalIntegrable
    (μ := volume) (a := 0) (b := T)
  have hil : IntervalIntegrable (fun v => J^2*a v-2*J*T) volume 0 T :=
    (hi.const_mul _).sub intervalIntegrable_const
  have hir : IntervalIntegrable (fun v => T^2*(a v)⁻¹) volume 0 T := hj.const_mul _
  have hid : (∫ v in (0:ℝ)..T, (J*a v-T)^2/a v) = J*(J*I-T^2) := by
    calc
      _ = ∫ v in (0:ℝ)..T, (J^2*a v-2*J*T)+T^2*(a v)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro v _
        field_simp [(hp v).ne']
        ring
      _ = J*(J*I-T^2) := by
        rw [intervalIntegral.integral_add hil hir,
          intervalIntegral.integral_sub (hi.const_mul (J^2))
            (intervalIntegrable_const (c := 2*J*T))]
        simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul]
        dsimp [I, J]
        ring
  rw [hid] at hpos
  have := (mul_pos_iff_of_pos_left hJ).mp hpos
  change T^2 < I*J
  nlinarith

theorem reciprocal_gain_identity (w : ℂ) (h₁ : w ≠ 1) (h₂ : w ≠ -1) :
    (gain w + (gain w)⁻¹)/2 - 1 = 2*w^2/(1-w^2) := by
  have hp : 1+w ≠ 0 := by intro h; apply h₂; linear_combination h
  have hm : 1-w ≠ 0 := sub_ne_zero.mpr h₁.symm
  have hs : 1-w^2 ≠ 0 := by
    rw [show 1-w^2 = (1-w)*(1+w) by ring]
    exact mul_ne_zero hm hp
  simp only [gain, inv_div]
  field_simp [hp,hm,hs]
  ring

/-- Theorem 1.3, equation (3.7), first equality: add reciprocal Cayley factors. -/
theorem prop16_identity (f : Flux) (x : ℝ) (Γ : RotationCircle f x) :
    (((g f x + g f (-x))/2 - M x : ℝ) : ℂ) =
      circleAverage Γ (fun w => 2*w^2/(1-w^2)) := by
  have ha := Γ.continuous_gain.intervalIntegrable (μ := volume) (a := 0) (b := Γ.T)
  have hb := Γ.continuous_reciprocal_gain.intervalIntegrable (μ := volume) (a := 0) (b := Γ.T)
  have hi : (fun v => 2*Γ.w v^2/(1-Γ.w v^2)) =
      (fun v => (gain (Γ.w v) + (1-Γ.w v)/(1+Γ.w v))/2-1) := by
    funext v
    simpa [gain, inv_div] using
      (reciprocal_gain_identity (Γ.w v) (Γ.ne_one v) (Γ.ne_neg_one v)).symm
  unfold circleAverage
  rw [hi, intervalIntegral.integral_sub ((ha.add hb).div_const 2)
    (intervalIntegrable_const), intervalIntegral.integral_div,
    intervalIntegral.integral_add ha hb, intervalIntegral.integral_const]
  have hm : (Γ.T:ℂ)/(2*Real.pi) = (M x:ℂ) := by exact_mod_cast Γ.mean_time
  have hh := Γ.height
  have hr := Γ.reciprocal_height
  change (2*Real.pi:ℂ)⁻¹ * (∫ v in (0:ℝ)..Γ.T, gain (Γ.w v)) = _ at hh
  push_cast
  simp only [sub_zero, Complex.real_smul, mul_one]
  rw [← hh, ← hr, ← hm]
  ring

/-- Theorem 1.3, (3.7), odd-parity signed square on the imaginary diameter. -/
theorem prop16_signed_square_odd (f : Flux) (x : ℝ) (Γ : RotationCircle f x)
    (hq : Odd f.q) :
    (((g f x+g f (-x))/2-M x:ℝ):ℂ) =
      -(1/2:ℂ)*circleAverage Γ (fun w => ((‖gain w-1‖^2:ℝ):ℂ)) := by
  rw [prop16_identity]
  have he (v : ℝ) : 2*Γ.w v^2/(1-Γ.w v^2) =
      -((‖gain (Γ.w v)-1‖^2:ℝ):ℂ)/2 := by
    rw [← reciprocal_gain_identity _ (Γ.ne_one v) (Γ.ne_neg_one v)]
    exact MainSteps.unit_signed_square _
      (MainSteps.imaginary_cayley_inverse _ (Γ.odd_imaginary hq v))
      (MainSteps.imaginary_cayley_unit _ (Γ.odd_imaginary hq v))
  unfold circleAverage
  calc
    _ = (2*Real.pi:ℂ)⁻¹ * (∫ v in (0:ℝ)..Γ.T,
        -((‖gain (Γ.w v)-1‖^2:ℝ):ℂ)/2) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro v _
      exact he v
    _ = _ := by
      rw [intervalIntegral.integral_div,intervalIntegral.integral_neg]
      ring

/-- Theorem 1.3, (3.7), even-parity signed square on the real diameter. -/
theorem prop16_signed_square_even (f : Flux) (x : ℝ) (Γ : RotationCircle f x)
    (hq : Even f.q) :
    (((g f x+g f (-x))/2-M x:ℝ):ℂ) =
      (1/2:ℂ)*circleAverage Γ (fun w =>
        (((Real.sqrt (gain w).re-(Real.sqrt (gain w).re)⁻¹)^2:ℝ):ℂ)) := by
  rw [prop16_identity]
  have he (v : ℝ) : 2*Γ.w v^2/(1-Γ.w v^2) =
      (((Real.sqrt (gain (Γ.w v)).re-(Real.sqrt (gain (Γ.w v)).re)⁻¹)^2:ℝ):ℂ)/2 := by
    rw [← reciprocal_gain_identity _ (Γ.ne_one v) (Γ.ne_neg_one v)]
    have hr : gain (Γ.w v) = ((gain (Γ.w v)).re:ℂ) := by
      apply Complex.ext
      · simp
      · simp [gain,Complex.div_im,Γ.even_real hq v]
    rw [hr]
    exact_mod_cast MainSteps.positive_signed_square _ (MainSteps.real_cayley_positive Γ hq v)
  unfold circleAverage
  calc
    _ = (2*Real.pi:ℂ)⁻¹ * (∫ v in (0:ℝ)..Γ.T,
        (((Real.sqrt (gain (Γ.w v)).re-(Real.sqrt (gain (Γ.w v)).re)⁻¹)^2:ℝ):ℂ)/2) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro v _
      exact he v
    _ = _ := by
      rw [intervalIntegral.integral_div]
      ring

/-- Strictness uses a nonconstant continuous multiplier and positive time. -/
theorem odd_circle_comparison (f : Flux) (x : ℝ) (hq : Odd f.q)
    (Γ : RotationCircle f x) : g f x = g f (-x) ∧ g f x < M x := by
  have heq : g f x = g f (-x) := by
    have hw : ∀ v, conj (Γ.w v) = -Γ.w v := by
      intro v
      apply Complex.ext <;> simp [Γ.odd_imaginary hq v]
    have he := congrArg conj Γ.height
    simp only [map_mul, map_inv₀, map_ofNat, Complex.conj_ofReal,
      ← intervalIntegral.intervalIntegral_conj] at he
    have hi : (fun v => conj ((1+Γ.w v)/(1-Γ.w v))) =
        (fun v => (1-Γ.w v)/(1+Γ.w v)) := by
      funext v
      simp [_root_.map_div, hw, sub_eq_add_neg]
    rw [hi, Γ.reciprocal_height] at he
    exact Complex.ofReal_injective he.symm
  refine ⟨heq,?_⟩
  -- (3.7): injectivity and nonconstancy make the negative square strict.
  have hs := prop16_signed_square_odd f x Γ hq
  unfold circleAverage at hs
  rw [intervalIntegral.integral_ofReal] at hs
  have hp := MainSteps.odd_square_integral_pos Γ
  have hπ : 0 < (2*Real.pi)⁻¹ := by positivity
  have hreal : (g f x+g f (-x))/2-M x =
      -(1/2:ℝ)*(2*Real.pi)⁻¹*(∫ v in (0:ℝ)..Γ.T, ‖gain (Γ.w v)-1‖^2) := by
    apply Complex.ofReal_injective
    push_cast at hs ⊢
    linear_combination hs
  have hneg : (g f x+g f (-x))/2-M x < 0 := by
    rw [hreal]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hπ) hp
  linarith

lemma chi_even_values (f : Flux) (hq : Even f.q) : chi f = 1 ∨ chi f = -1 := by
  obtain ⟨k, hk⟩ := hq
  have hc : chi f = (-1:ℝ)^k := by
    unfold chi
    rw [hk]
    push_cast
    rw [show Real.pi*((k:ℝ)+k)/2 = (k:ℝ)*Real.pi by ring,
      Real.cos_nat_mul_pi]
  rw [hc]
  exact neg_one_pow_eq_or ℝ k

lemma mean_integral_comparisons (T m c : ℝ) (hT : 0 < T) (hc : 0 < c)
    (hm : m = c*T) (a : ℝ → ℝ) (ha : Continuous a) (hp : ∀ v, 0 < a v) :
    ((∀ v, 1 < a v) →
      m < c*(∫ v in (0:ℝ)..T, a v) ∧
      c*(∫ v in (0:ℝ)..T, (a v)⁻¹) < m) ∧
    ((∀ v, a v < 1) →
      c*(∫ v in (0:ℝ)..T, a v) < m ∧
      m < c*(∫ v in (0:ℝ)..T, (a v)⁻¹)) := by
  have hr := ha.inv₀ (fun v => (hp v).ne')
  have ht : (∫ _v in (0:ℝ)..T, (1:ℝ)) = T := by simp
  constructor
  · intro hh
    have h₁ := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hT continuousOn_const ha.continuousOn (fun v _ => (hh v).le)
      ⟨0, ⟨le_rfl, hT.le⟩, hh 0⟩
    have h₂ := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hT hr.continuousOn continuousOn_const
      (fun v _ => (inv_lt_one_of_one_lt₀ (hh v)).le)
      ⟨0, ⟨le_rfl, hT.le⟩, inv_lt_one_of_one_lt₀ (hh 0)⟩
    rw [ht] at h₁ h₂
    rw [hm]
    exact ⟨mul_lt_mul_of_pos_left h₁ hc, mul_lt_mul_of_pos_left h₂ hc⟩
  · intro hh
    have h₁ := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hT ha.continuousOn continuousOn_const (fun v _ => (hh v).le)
      ⟨0, ⟨le_rfl, hT.le⟩, hh 0⟩
    have h₂ := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hT continuousOn_const hr.continuousOn
      (fun v _ => (one_lt_inv₀ (hp v) |>.mpr (hh v)).le)
      ⟨0, ⟨le_rfl, hT.le⟩, (one_lt_inv₀ (hp 0)).mpr (hh 0)⟩
    rw [ht] at h₁ h₂
    rw [hm]
    exact ⟨mul_lt_mul_of_pos_left h₁ hc, mul_lt_mul_of_pos_left h₂ hc⟩

theorem even_circle_comparison (f : Flux) (x : ℝ) (hq : Even f.q)
    (hx : 0 < x ∧ x < 1) (Γ : RotationCircle f x) :
    g f (-chi f*x) < M x ∧ M x < g f (chi f*x) ∧
      M x^2 < g f x*g f (-x) := by
  let r : ℝ → ℝ := fun v => (Γ.w v).re
  let a : ℝ → ℝ := fun v => (1+r v)/(1-r v)
  let c : ℝ := (2*Real.pi)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hr : ∀ v, -1 < r v ∧ r v < 1 := by
    intro v
    exact abs_lt.mp ((Complex.abs_re_le_norm (Γ.w v)).trans_lt (Γ.disk v))
  have hw : ∀ v, Γ.w v = (r v:ℂ) := by
    intro v
    apply Complex.ext
    · rfl
    · simpa using Γ.even_real hq v
  have ha : Continuous a :=
    (continuous_const.add (Complex.continuous_re.comp Γ.continuous)).div
      (continuous_const.sub (Complex.continuous_re.comp Γ.continuous))
      (fun v => (sub_pos.mpr (hr v).2).ne')
  have hp : ∀ v, 0 < a v := by
    intro v
    exact div_pos (by linarith [(hr v).1]) (by linarith [(hr v).2])
  have hga : ∀ v, gain (Γ.w v) = (a v:ℂ) := by
    intro v
    rw [hw]
    dsimp [gain, a]
    push_cast
    rfl
  have hgi : ∀ v, (1-Γ.w v)/(1+Γ.w v) = ((a v)⁻¹:ℝ) := by
    intro v
    rw [show (1-Γ.w v)/(1+Γ.w v) = (gain (Γ.w v))⁻¹ by simp [gain], hga]
    simp
  have hg : g f x = c*(∫ v in (0:ℝ)..Γ.T, a v) := by
    have hh := Γ.height
    change (2*Real.pi:ℂ)⁻¹ * (∫ v in (0:ℝ)..Γ.T, gain (Γ.w v)) = _ at hh
    simp_rw [hga] at hh
    rw [intervalIntegral.integral_ofReal] at hh
    exact_mod_cast hh.symm
  have hg' : g f (-x) = c*(∫ v in (0:ℝ)..Γ.T, (a v)⁻¹) := by
    have hh := Γ.reciprocal_height
    simp_rw [hgi] at hh
    rw [intervalIntegral.integral_ofReal] at hh
    exact_mod_cast hh.symm
  have hm : M x = c*Γ.T := by rw [← Γ.mean_time]; dsimp [c]; ring
  have hav : ∃ u ∈ Icc 0 Γ.T, ∃ v ∈ Icc 0 Γ.T, a u ≠ a v := by
    obtain ⟨u, hu, v, hv, hne⟩ := Γ.varies
    refine ⟨u, hu, v, hv, fun he => hne ?_⟩
    have he' : r u = r v := by
      dsimp [a] at he
      field_simp [(sub_pos.mpr (hr u).2).ne', (sub_pos.mpr (hr v).2).ne'] at he
      nlinarith
    rw [hw u, hw v, he']
  have hprod : M x^2 < g f x*g f (-x) := by
    have hs := strict_reciprocal_integral Γ.T Γ.positive_period a ha hp hav
    rw [hg, hg', hm]
    calc
      (c*Γ.T)^2 = c^2*Γ.T^2 := by ring
      _ < c^2*((∫ v in (0:ℝ)..Γ.T, a v)*(∫ v in (0:ℝ)..Γ.T, (a v)⁻¹)) :=
        mul_lt_mul_of_pos_left hs (sq_pos_of_pos hc)
      _ = _ := by ring
  have hcmp := mean_integral_comparisons Γ.T (M x) c Γ.positive_period hc hm a ha hp
  rcases chi_even_values f hq with hchi | hchi
  · have hs : ∀ v, 0 < r v := by
      intro v
      have hh := Γ.even_sign hq v
      simp only [hchi, one_mul, realSign, hx.1, if_pos] at hh
      dsimp [r]
      split_ifs at hh <;> norm_num at hh <;> assumption
    have hh := hcmp.1 (fun v => (lt_div_iff₀ (by linarith [(hr v).2])).mpr (by linarith [hs v]))
    simpa [hchi, hg, hg'] using And.intro hh.2 (And.intro hh.1 hprod)
  · have hs : ∀ v, r v < 0 := by
      intro v
      have hh := Γ.even_sign hq v
      simp only [hchi, neg_one_mul, realSign, show ¬0 < -x by linarith [hx.1],
        show -x < 0 by linarith [hx.1], if_false, if_true] at hh
      dsimp [r]
      split_ifs at hh <;> norm_num at hh <;> assumption
    have hh := hcmp.2 (fun v => (div_lt_iff₀ (by linarith [(hr v).2])).mpr (by linarith [hs v]))
    simpa [hchi, hg, hg'] using And.intro hh.1 (And.intro hh.2 hprod)

structure PointwiseComparisons : Prop where
  odd : ∀ f, Odd f.q → ∀ x, 0 < x → x < 1 →
    1 ≤ g f x ∧ g f x = g f (-x) ∧ g f x < M x
  even : ∀ f, Even f.q → ∀ x, 0 < x → x < 1 →
    g f (-chi f*x) < M x ∧ M x < g f (chi f*x) ∧
      M x^2 < g f x*g f (-x) ∧ 2*M x < g f x+g f (-x)

/-- Theorem 1.3: signed squares (3.7), the cut-path lower bound, and
strict Cauchy–Schwarz for the separate product comparison. -/
theorem prop16 (circles : CircleMeasurement) : PointwiseComparisons := by
  constructor
  · intro f hq x hx hx1
    obtain ⟨Γ⟩ := circles f x (by simpa [abs_of_pos hx] using hx)
      (by simpa [abs_of_pos hx] using hx1)
    obtain ⟨heq,hlt⟩ := odd_circle_comparison f x hq Γ
    exact ⟨prop1_odd_lower f hq x ⟨by linarith, hx1⟩, heq, hlt⟩
  · intro f hq x hx hx1
    obtain ⟨Γ⟩ := circles f x (by simpa [abs_of_pos hx] using hx)
      (by simpa [abs_of_pos hx] using hx1)
    obtain ⟨hlo,hhi,hprod⟩ := even_circle_comparison f x hq ⟨hx,hx1⟩ Γ
    -- (3.7), independently of the product comparison: integrate a positive square.
    have hs := prop16_signed_square_even f x Γ hq
    unfold circleAverage at hs
    rw [intervalIntegral.integral_ofReal] at hs
    have hreal : (g f x+g f (-x))/2-M x =
        (1/2:ℝ)*(2*Real.pi)⁻¹*(∫ v in (0:ℝ)..Γ.T,
          (Real.sqrt (gain (Γ.w v)).re-(Real.sqrt (gain (Γ.w v)).re)⁻¹)^2) := by
      apply Complex.ofReal_injective
      push_cast at hs ⊢
      linear_combination hs
    have hp := MainSteps.even_square_integral_pos Γ hq
    have hpos : 0 < (g f x+g f (-x))/2-M x := by
      rw [hreal]
      exact mul_pos (mul_pos (by norm_num) (by positivity)) hp
    exact ⟨hlo,hhi,hprod,by linarith⟩

/-- Symmetric integration of an even function, also with Lean's zero value
for a nonintegrable Bochner integral. -/
lemma integral_even_symmetric (h : ℝ → ℝ) (he : ∀ x, h (-x) = h x)
    (a : ℝ) (ha : 0 ≤ a) :
    (∫ x in -a..a, h x) = 2*(∫ x in (0:ℝ)..a, h x) := by
  have he' : (fun x => h (-x)) = h := funext he
  have hn : (∫ x in -a..0, h x) = ∫ x in (0:ℝ)..a, h x := by
    simpa only [he', neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg h (a := -a) (b := 0))
  by_cases hi : IntervalIntegrable h volume 0 a
  · have hi' : IntervalIntegrable h volume (-a) 0 := by
      simpa only [he', neg_zero] using ((IntervalIntegrable.iff_comp_neg (f := h)).mp hi).symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hi' hi, hn]
    ring
  · have hn' : ¬IntervalIntegrable h volume (-a) a := by
      intro hh
      apply hi
      apply hh.mono_set
      rw [uIcc_of_le ha, uIcc_of_le (by linarith : -a ≤ a)]
      exact Icc_subset_Icc (by linarith) le_rfl
    rw [intervalIntegral.integral_undef hi, intervalIntegral.integral_undef hn']
    ring

lemma reference_scaled_integral (t : ℝ) (ht : 0 ≤ t) :
    (4/Real.pi)*(∫ s in (0:ℝ)..t, K (s/4)) =
      4*(∫ x in (-t/4)..t/4, M x) := by
  rw [intervalIntegral.integral_comp_div K (by norm_num : (4:ℝ) ≠ 0)]
  simp only [zero_div, smul_eq_mul]
  rw [show -t/4 = -(t/4) by ring,
    integral_even_symmetric M reference_even (t/4) (by positivity)]
  simp only [M, intervalIntegral.integral_const_mul]
  ring

/-- Theorem 1.3, final proof paragraph: integrate (3.7) over the symmetric
window, including t₀=4. Its pointwise sign comes from the signed squares. -/
theorem parity_integrated (pointwise : PointwiseComparisons) (f : Flux)
    (t₀ : ℝ) (ht₀ : 0 < t₀) (ht₄ : t₀ ≤ 4) :
    realSign (sublevelExcess f t₀) = (-1:ℝ)^f.q := by
  let a := t₀/4
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := by dsimp [a]; linarith
  have hsub : Set.uIcc (-a) a ⊆ Set.uIcc (-1) 1 := by
    rw [uIcc_of_le (by linarith : -a ≤ a), uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Icc_subset_Icc (by linarith) ha₁
  have hg := (density_intervalIntegrable f).mono_set hsub
  have hm := reference_intervalIntegrable.mono_set hsub
  have he : IntervalIntegrable (error f) volume (-a) a := hg.sub hm
  have he₁ : IntervalIntegrable (error f) volume 0 a := he.mono_set (by
    rw [uIcc_of_le ha.le, uIcc_of_le (by linarith : -a ≤ a)]
    exact Icc_subset_Icc (by linarith) le_rfl)
  have he₂ : IntervalIntegrable (error f) volume (-a) 0 := he.mono_set (by
    rw [uIcc_of_le (by linarith : -a ≤ (0:ℝ)), uIcc_of_le (by linarith : -a ≤ a)]
    exact Icc_subset_Icc le_rfl ha.le)
  have hen : IntervalIntegrable (fun x => error f (-x)) volume 0 a := by
    simpa only [neg_neg, neg_zero] using
      ((IntervalIntegrable.iff_comp_neg (f := error f)).mp he₂).symm
  -- This is precisely the left side of the signed-square identity (3.7).
  let D : ℝ → ℝ := fun x => (g f x+g f (-x))/2-M x
  have hDE : D = fun x => (error f x+error f (-x))/2 := by
    funext x
    dsimp [D,error]
    rw [reference_even]
    ring
  have hD : IntervalIntegrable D volume 0 a := by
    rw [hDE]
    exact (he₁.add hen).div_const 2
  have hid : sublevelExcess f t₀ = 8*(∫ x in (0:ℝ)..a, D x) := by
    unfold sublevelExcess
    rw [sublevel_density f t₀ ht₀.le ht₄, reference_scaled_integral t₀ ht₀.le]
    simp only [neg_div]
    change 4*(∫ x in -a..a, g f x)-4*(∫ x in -a..a, M x) = _
    rw [← mul_sub, ← intervalIntegral.integral_sub hg hm]
    change 4*(∫ x in -a..a, error f x) = _
    rw [show (∫ x in (0:ℝ)..a, D x) =
        ((∫ x in (0:ℝ)..a, error f x)+(∫ x in -a..0, error f x))/2 by
      rw [hDE,intervalIntegral.integral_div,intervalIntegral.integral_add he₁ hen,
        intervalIntegral.integral_comp_neg]
      simp]
    rw [← intervalIntegral.integral_add_adjacent_intervals he₂ he₁]
    ring
  rcases Nat.even_or_odd f.q with hq | hq
  · have hpos : 0 < ∫ x in (0:ℝ)..a, D x := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on hD _ ha
      intro x hx
      have hx₁ : x < 1 := lt_of_lt_of_le hx.2 ha₁
      have hh := (pointwise.even f hq x hx.1 hx₁).2.2.2
      dsimp [D]
      linarith
    have hs : 0 < sublevelExcess f t₀ := by rw [hid]; positivity
    simp [realSign, hs, hq.neg_one_pow]
  · have hpos : 0 < ∫ x in (0:ℝ)..a, -D x := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on hD.neg _ ha
      intro x hx
      have hx₁ : x < 1 := lt_of_lt_of_le hx.2 ha₁
      obtain ⟨_, heq, hlt⟩ := pointwise.odd f hq x hx.1 hx₁
      dsimp [D]
      rw [← heq]
      linarith
    rw [intervalIntegral.integral_neg] at hpos
    have hs : sublevelExcess f t₀ < 0 := by rw [hid]; linarith
    simp [realSign, hs, not_lt.mpr hs.le, hq.neg_one_pow]

theorem full_sublevel_excess (f : Flux) :
    sublevelExcess f 4 = bandwidth f-target := by
  have hs : sublevelLength f 4 = (spectralLength f).toReal := by
    rw [sublevelLength, spectralLength, prop1_spectrum]
  unfold sublevelExcess
  rw [hs, reference_scaled_integral 4 (by norm_num)]
  norm_num only [neg_div, neg_one_mul, div_self (by norm_num : (4:ℝ) ≠ 0)]
  rw [reference_band_integral]
  rfl

theorem sign_negative {a : ℝ} (h : realSign a = -1) : a < 0 := by
  unfold realSign at h
  split_ifs at h with hp hn
  · norm_num at h
  · exact hn
  · norm_num at h

theorem sign_positive {a : ℝ} (h : realSign a = 1) : 0 < a := by
  unfold realSign at h
  split_ifs at h with hp hn
  · exact hp
  · norm_num at h
  · norm_num at h

theorem parity_bandwidth (pointwise : PointwiseComparisons) :
    (∀ f, Odd f.q → bandwidth f < target) ∧
      (∀ f, Even f.q → target < bandwidth f) := by
  constructor
  · intro f hq
    have hs := parity_integrated pointwise f 4 (by norm_num) le_rfl
    rw [full_sublevel_excess] at hs
    have he : (-1:ℝ)^f.q = -1 := hq.neg_one_pow
    rw [he] at hs
    linarith [sign_negative hs]
  · intro f hq
    have hs := parity_integrated pointwise f 4 (by norm_num) le_rfl
    rw [full_sublevel_excess] at hs
    have he : (-1:ℝ)^f.q = 1 := hq.neg_one_pow
    rw [he] at hs
    linarith [sign_positive hs]

end HarperSquare
