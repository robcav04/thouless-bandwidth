import HarperSquare.Reduction
import Mathlib.Analysis.Analytic.Order

/-! Example 8.4: read off a quadratic coefficient from the printed
analytic expansion with fourth-order remainder. This is only Taylor
bookkeeping; the residue and implicit cubic calculations remain the
existing middle-root argument. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
open Filter Asymptotics
namespace HarperSquare.LayerSteps

theorem quadratic_coefficient_of_remainder (f : ℝ → ℝ) (a : ℝ)
    (ha : AnalyticAt ℝ f 0)
    (hO : IsBigO (𝓝 (0:ℝ)) (fun x => f x-1-a*x^2) (fun x => x^4)) :
    taylor f 2 = a := by
  let R : ℝ → ℝ := fun x => f x-1-a*x^2
  have hR : AnalyticAt ℝ R 0 := by dsimp [R]; fun_prop
  have horder : (3:ℕ∞) ≤ analyticOrderAt R 0 := by
    by_cases htop : analyticOrderAt R 0 = ⊤
    · simp [htop]
    by_contra hn
    have hk : analyticOrderNatAt R 0 < 3 := by
      have hh : analyticOrderAt R 0 < (3:ℕ∞) := lt_of_not_ge hn
      rw [← Nat.cast_analyticOrderNatAt htop] at hh
      exact_mod_cast hh
    have htheta := hR.isTheta_pow_sub htop
    simp only [sub_zero] at htheta
    have hself := (htheta.symm.isBigO.trans hO).trans_isLittleO
      (isLittleO_pow_pow (𝕜 := ℝ) (show analyticOrderNatAt R 0 < 4 by omega))
    have hz : ∀ᶠ x : ℝ in 𝓝 0, x^(analyticOrderNatAt R 0)=0 := by
      filter_upwards [hself.bound (by norm_num : (0:ℝ)<1/2)] with x hx
      have hh : ‖x^(analyticOrderNatAt R 0)‖=0 := by nlinarith [norm_nonneg (x^(analyticOrderNatAt R 0))]
      exact norm_eq_zero.mp hh
    have hnz : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hx
    obtain ⟨x,hx,hxz⟩ := ((hz.filter_mono nhdsWithin_le_nhds).and hnz).exists
    exact pow_ne_zero _ hxz hx
  have hd := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR).mp horder 2 (by norm_num)
  change iteratedDeriv 2 (fun x => (f x-1)-a*x^2) 0=0 at hd
  have hleft : ContDiffAt ℝ 2 (fun x : ℝ => f x-1) 0 := ha.contDiffAt.sub contDiffAt_const
  have hright : ContDiffAt ℝ 2 (fun x : ℝ => a*x^2) 0 := by fun_prop
  rw [iteratedDeriv_fun_sub (f := fun x : ℝ => f x-1)
      (g := fun x : ℝ => a*x^2) hleft hright,
    iteratedDeriv_fun_sub (f := f) (g := fun _ : ℝ => (1:ℝ))
      ha.contDiffAt analyticAt_const.contDiffAt,
    iteratedDeriv_const_mul_field] at hd
  norm_num [iteratedDeriv_const, iteratedDeriv_fun_pow_zero] at hd
  norm_num [taylor, smul_eq_mul]
  linarith

end HarperSquare.LayerSteps
