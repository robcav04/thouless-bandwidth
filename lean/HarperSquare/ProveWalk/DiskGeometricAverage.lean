import HarperSquare.ProveWalk.DiskPoissonAverage

/-! Proposition 7.3 Step 3: the same uniform geometric
series gives the two stopped Herglotz readouts. Real Fourier moments
make their averaged imaginary parts vanish. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set MeasureTheory
namespace HarperSquare.ProveWalk

lemma disk_power_integral_series (w : ℝ → ℂ) (hc : Continuous w) (T : ℝ) (hT : 0 ≤ T)
    (hd : ∀ v, ‖w v‖ < 1) :
    HasSum (fun n : ℕ => ∫ v in (0:ℝ)..T, w v^n) (∫ v in (0:ℝ)..T, (1-w v)⁻¹) := by
  obtain ⟨ρ,hρ0,hρ1,hρ⟩ := compact_disk_radius w hc T hT hd
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0:ℝ)) (b := T) (F := fun n v => w v^n) (fun n _ => ρ^n)
  · intro n
    exact (hc.pow n).aestronglyMeasurable
  · intro n
    apply Filter.Eventually.of_forall
    intro v hv
    have hv' : v ∈ Ioc 0 T := by simpa only [uIoc_of_le hT] using hv
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hρ v ⟨hv'.1.le,hv'.2⟩) n
  · exact Filter.Eventually.of_forall (fun _ _ => summable_geometric_of_abs_lt_one (by
      rw [abs_of_nonneg hρ0]; exact hρ1))
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun v _ => hasSum_geometric_of_norm_lt_one (hd v))

lemma disk_herglotz_average_im_zero (w : ℝ → ℂ) (hc : Continuous w) (T : ℝ) (hT : 0 ≤ T)
    (hd : ∀ v, ‖w v‖ < 1)
    (hm : ∀ n : ℕ, ((2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, w v^n)).im = 0) :
    ((2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, (1+w v)/(1-w v))).im = 0 := by
  have hs := (disk_power_integral_series w hc T hT hd).mul_left (2*Real.pi:ℂ)⁻¹
  have hsi := Complex.imCLM.hasSum hs
  have hzero : HasSum (fun _ : ℕ => (0:ℝ))
      (((2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, (1-w v)⁻¹)).im) :=
    hsi.congr_fun (fun n => (hm n).symm)
  have hInv : (((2*Real.pi:ℂ)⁻¹*(∫ v in (0:ℝ)..T, (1-w v)⁻¹)).im) = 0 :=
    hzero.unique (hasSum_zero)
  have hden (v : ℝ) : 1-w v ≠ 0 := by
    intro he
    have hw := hd v
    rw [← sub_eq_zero.mp he,norm_one] at hw
    exact (lt_irrefl 1) hw
  have hIc : IntervalIntegrable (fun v => (1-w v)⁻¹) volume 0 T :=
    ((continuous_const.sub hc).inv₀ hden).intervalIntegrable _ _
  have he : (fun v => (1+w v)/(1-w v)) = (fun v => 2*(1-w v)⁻¹-1) := by
    funext v
    field_simp [hden v]
    <;> ring
  rw [he,intervalIntegral.integral_sub (hIc.const_mul (2:ℂ)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
  let α : ℝ := (2*Real.pi)⁻¹
  have hα : (2*Real.pi:ℂ)⁻¹ = (α:ℂ) := by dsimp [α]; push_cast; rfl
  rw [hα] at hInv ⊢
  have halg (I : ℂ) : (α:ℂ)*(2*I-((T-0:ℝ) • (1:ℂ))) = 2*((α:ℂ)*I)-(α*T:ℝ) := by
    simp only [Complex.real_smul,sub_zero,Complex.ofReal_mul,mul_one]
    ring
  rw [halg]
  simp [Complex.mul_im,hInv]

end HarperSquare.ProveWalk
