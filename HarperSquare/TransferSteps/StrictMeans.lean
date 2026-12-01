import HarperSquare.MeasureTools

/-! Proposition 4.2's final inequalities: positive A<1 gives the
straddling means, (A-1)²/A gives the signed-square excess, and the
strict Cauchy--Schwarz square gives the product inequality when A varies. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
namespace HarperSquare.TransferSteps

theorem positive_interval_integral (T : ℝ) (hT : 0<T) (g : ℝ → ℝ)
    (hg : Continuous g) (h0 : ∀ u, 0≤g u) (hp : ∃ u∈Icc 0 T, 0<g u) :
    0 < ∫ u in (0:ℝ)..T, g u := by
  simpa only [intervalIntegral.integral_zero] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hT continuous_const.continuousOn hg.continuousOn (fun u _ => h0 u) hp

theorem strict_weighted_means (T c : ℝ) (hT : 0<T) (hc : 0<c)
    (r A : ℝ → ℝ) (hr : Continuous r) (hA : Continuous A)
    (hr0 : ∀ u, 0<r u) (hA0 : ∀ u, 0<A u) (hA1 : ∀ u, A u<1)
    (hvar : ∃ s∈Icc 0 T, ∃ t∈Icc 0 T, A s≠A t) :
    let m := c*(∫ u in (0:ℝ)..T, r u)
    let a := c*(∫ u in (0:ℝ)..T, r u*A u)
    let b := c*(∫ u in (0:ℝ)..T, r u/A u)
    a<m ∧ m<b ∧ 2*m<a+b ∧ m^2<a*b := by
  let m := ∫ u in (0:ℝ)..T, r u
  let a := ∫ u in (0:ℝ)..T, r u*A u
  let b := ∫ u in (0:ℝ)..T, r u/A u
  have hri := hr.intervalIntegrable (μ := volume) 0 T
  have hai : IntervalIntegrable (fun u => r u*A u) volume 0 T := (hr.mul hA).intervalIntegrable 0 T
  have hbi : IntervalIntegrable (fun u => r u/A u) volume 0 T := (hr.div hA (fun u => (hA0 u).ne')).intervalIntegrable 0 T
  have ham : a<m := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hT (hr.mul hA).continuousOn hr.continuousOn
    (fun u _ => (mul_lt_of_lt_one_right (hr0 u) (hA1 u)).le)
    ⟨0,⟨le_rfl,hT.le⟩,mul_lt_of_lt_one_right (hr0 0) (hA1 0)⟩
  have hmb : m<b := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hT hr.continuousOn (hr.div hA (fun u => (hA0 u).ne')).continuousOn
    (fun u _ => (lt_div_iff₀ (hA0 u)).mpr (mul_lt_of_lt_one_right (hr0 u) (hA1 u)) |>.le)
    ⟨0,⟨le_rfl,hT.le⟩,(lt_div_iff₀ (hA0 0)).mpr (mul_lt_of_lt_one_right (hr0 0) (hA1 0))⟩
  have hsquare (u : ℝ) : r u*A u+r u/A u-2*r u = r u*(A u-1)^2/A u := by
    field_simp [(hA0 u).ne']
    <;> ring
  have hsum : 2*m<a+b := by
    have hp (u : ℝ) : 2*r u<r u*A u+r u/A u := by
      have hh : 0<r u*(A u-1)^2/A u := div_pos
        (mul_pos (hr0 u) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hA1 u).ne))) (hA0 u)
      rw [← hsquare] at hh
      linarith
    have hh := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hT (continuous_const.mul hr).continuousOn
      ((hr.mul hA).add (hr.div hA (fun u => (hA0 u).ne'))).continuousOn
      (fun u _ => (hp u).le) ⟨0,⟨le_rfl,hT.le⟩,hp 0⟩
    change (∫ u in (0:ℝ)..T, 2*r u)<
      ∫ u in (0:ℝ)..T, r u*A u+r u/A u at hh
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hai hbi] at hh
    exact hh
  have hb : 0<b := positive_interval_integral T hT _
    (hr.div hA (fun u => (hA0 u).ne')) (fun u => (div_pos (hr0 u) (hA0 u)).le)
    ⟨0,⟨le_rfl,hT.le⟩,div_pos (hr0 0) (hA0 0)⟩
  let v := m/b
  have hvar' : ∃ u∈Icc 0 T, A u≠v := by
    obtain ⟨s,hs,t,ht,hst⟩ := hvar
    by_cases hh : A s=v
    · exact ⟨t,ht,fun he => hst (hh.trans he.symm)⟩
    · exact ⟨s,hs,hh⟩
  have hpos : 0<∫ u in (0:ℝ)..T, r u*(A u-v)^2/A u := by
    apply positive_interval_integral T hT
    · exact (hr.mul ((hA.sub continuous_const).pow 2)).div hA (fun u => (hA0 u).ne')
    · intro u; exact div_nonneg (mul_nonneg (hr0 u).le (sq_nonneg _)) (hA0 u).le
    · obtain ⟨u,hu,hne⟩ := hvar'
      exact ⟨u,hu,div_pos (mul_pos (hr0 u) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (hA0 u)⟩
  have hexp (u : ℝ) : r u*(A u-v)^2/A u =
      r u*A u-2*v*r u+v^2*(r u/A u) := by
    field_simp [(hA0 u).ne']
    <;> ring
  simp_rw [hexp] at hpos
  rw [intervalIntegral.integral_add (hai.sub (hri.const_mul _)) (hbi.const_mul _),
    intervalIntegral.integral_sub hai (hri.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hpos
  change 0<a-2*v*m+v^2*b at hpos
  have hid : (a-2*v*m+v^2*b)*b=a*b-m^2 := by
    dsimp [v]
    field_simp [hb.ne']
    <;> ring
  have hprod : m^2<a*b := by have hh := mul_pos hpos hb; rw [hid] at hh; linarith
  dsimp only
  refine ⟨mul_lt_mul_of_pos_left ham hc,mul_lt_mul_of_pos_left hmb hc,?_,?_⟩
  · nlinarith [mul_lt_mul_of_pos_left hsum hc]
  · have hh := mul_lt_mul_of_pos_left hprod (sq_pos_of_pos hc)
    nlinarith

end HarperSquare.TransferSteps
