import HarperSquare.ProveWalk.DiskPoissonSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact

/-! Proposition 7.3 Step 3: compactness bounds |w| by
one fixed radius below one. The geometric Fourier series of the Poisson
kernel can therefore be integrated term by term in positive elapsed time. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set MeasureTheory
namespace HarperSquare.ProveWalk

lemma compact_disk_radius (w : ℝ → ℂ) (hc : Continuous w) (T : ℝ) (hT : 0 ≤ T)
    (hd : ∀ v, ‖w v‖ < 1) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ v ∈ Icc 0 T, ‖w v‖ ≤ ρ := by
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,le_rfl,hT⟩ hc.norm.continuousOn
  exact ⟨‖w v‖,norm_nonneg _,hd v,fun r hr => hmax hr⟩

lemma disk_poisson_average_series (w : ℝ → ℂ) (hc : Continuous w) (T : ℝ) (hT : 0 ≤ T)
    (hd : ∀ v, ‖w v‖ < 1) (k : ℝ) :
    HasSum (fun n : ℕ => 2*(phase (((n+1:ℕ):ℝ)*k)*
      ((2*Real.pi:ℂ)⁻¹ * ∫ v in (0:ℝ)..T, w v^(n+1))).re)
      ((2*Real.pi)⁻¹*(∫ v in (0:ℝ)..T, (1-‖w v‖^2)/‖phase (-k)-w v‖^2)-T/(2*Real.pi)) := by
  obtain ⟨ρ,hρ0,hρ1,hρ⟩ := compact_disk_radius w hc T hT hd
  let F : ℕ → ℝ → ℝ := fun n v => 2*(phase (((n+1:ℕ):ℝ)*k)*w v^(n+1)).re
  let P : ℝ → ℝ := fun v => (1-‖w v‖^2)/‖phase (-k)-w v‖^2
  have hden (v : ℝ) : ‖phase (-k)-w v‖^2 ≠ 0 := by
    apply pow_ne_zero
    apply norm_ne_zero_iff.mpr
    intro he
    have hwv := hd v
    rw [← sub_eq_zero.mp he,disk_phase_norm] at hwv
    exact (lt_irrefl 1) hwv
  have hPc : Continuous P := (continuous_const.sub (hc.norm.pow 2)).div
    ((continuous_const.sub hc).norm.pow 2) hden
  have hb (n : ℕ) (v : ℝ) (hv : v ∈ Icc 0 T) : ‖F n v‖ ≤ 2*ρ^n := by
    have hp : ‖w v‖^(n+1) ≤ ρ^(n+1) := pow_le_pow_left₀ (norm_nonneg _) (hρ v hv) _
    have hp' : ρ^(n+1) ≤ ρ^n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hρ0 _) hρ1.le
    calc
      ‖F n v‖ = 2*|(phase (((n+1:ℕ):ℝ)*k)*w v^(n+1)).re| := by
        simp only [F,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      _ ≤ 2*‖phase (((n+1:ℕ):ℝ)*k)*w v^(n+1)‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
      _ = 2*‖w v‖^(n+1) := by rw [norm_mul,disk_phase_norm,norm_pow,one_mul]
      _ ≤ 2*ρ^(n+1) := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ ≤ 2*ρ^n := mul_le_mul_of_nonneg_left hp' (by norm_num)
  have hFc (n : ℕ) : Continuous (F n) := by
    have hprod : Continuous (fun v => phase (((n+1:ℕ):ℝ)*k)*w v^(n+1)) := continuous_const.mul (hc.pow (n+1))
    exact (Complex.continuous_re.comp hprod).const_mul 2
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0:ℝ)) (b := T) (F := F) (f := fun v => P v-1)
    (fun n _ => 2*ρ^n) (fun n => (hFc n).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (fun v hv => hb n v (by
      have hv' : v ∈ Ioc 0 T := by simpa only [uIoc_of_le hT] using hv
      exact ⟨hv'.1.le,hv'.2⟩)))
    (Filter.Eventually.of_forall (fun _ _ => (summable_geometric_of_abs_lt_one (by
      rw [abs_of_nonneg hρ0]; exact hρ1)).mul_left (2:ℝ))) intervalIntegrable_const
    (Filter.Eventually.of_forall (fun v _ => disk_poisson_series (w v) (hd v) k))
  let α : ℝ := (2*Real.pi)⁻¹
  have hn := hs.mul_left α
  have hα : (2*Real.pi:ℂ)⁻¹ = (α:ℂ) := by dsimp [α]; push_cast; rfl
  have hterm (n : ℕ) : α*(∫ v in (0:ℝ)..T, F n v) =
      2*(phase (((n+1:ℕ):ℝ)*k)*((2*Real.pi:ℂ)⁻¹*∫ v in (0:ℝ)..T, w v^(n+1))).re := by
    have hIc : IntervalIntegrable (fun v => phase (((n+1:ℕ):ℝ)*k)*w v^(n+1)) volume 0 T :=
      (continuous_const.mul (hc.pow (n+1))).intervalIntegrable _ _
    have hRe : (∫ v in (0:ℝ)..T, (phase (((n+1:ℕ):ℝ)*k)*w v^(n+1)).re) =
        (∫ v in (0:ℝ)..T, phase (((n+1:ℕ):ℝ)*k)*w v^(n+1)).re := by
      simpa only using! intervalIntegral.intervalIntegral_re hIc
    rw [show (F n) = (fun v => 2*(phase (((n+1:ℕ):ℝ)*k)*w v^(n+1)).re) from rfl,
      intervalIntegral.integral_const_mul,hRe,
      intervalIntegral.integral_const_mul,hα]
    have he : phase (((n+1:ℕ):ℝ)*k)*((α:ℂ)*(∫ v in (0:ℝ)..T, w v^(n+1))) =
        (α:ℂ)*(phase (((n+1:ℕ):ℝ)*k)*(∫ v in (0:ℝ)..T, w v^(n+1))) := by ring
    rw [he]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  convert hn.congr_fun (fun n => (hterm n).symm) using 1
  rw [intervalIntegral.integral_sub (hPc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul,mul_one]
  dsimp [α,P]
  ring

end HarperSquare.ProveWalk
