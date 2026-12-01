import HarperSquare.ProveFlow.ComplexODEBasics

noncomputable section
open Set Filter Metric
open scoped Topology
namespace HarperSquare.ProveFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem complex_disk_preserves_locally_closed (R : ℝ) (hR : 0 < R)
    (V : E → E) (K U : Set E) (hK : closure K ∩ U ⊆ K)
    (hlocal : ∀ p ∈ K, p ∈ U → ∃ c : ℂ → E, c 0 = p ∧
      ∀ᶠ t in 𝓝 (0:ℂ), c t ∈ K ∧ HasDerivAt c (V (c t)) t)
    (α : ℂ → E) (hD : ∀ t ∈ ball (0:ℂ) R, HasDerivAt α (V (α t)) t)
    (hV : ∀ t ∈ ball (0:ℂ) R, AnalyticAt ℂ V (α t))
    (hU : ∀ t ∈ ball (0:ℂ) R, α t ∈ U) (hzero : α 0 ∈ K) :
    ∀ t ∈ ball (0:ℂ) R, α t ∈ K := by
  intro z hz
  by_cases hz0 : z = 0
  · simpa only [hz0] using hzero
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let B : ℝ := R/‖z‖
  have hB : 1 < B := (lt_div_iff₀ hn).mpr (by simpa only [one_mul,mem_ball,dist_eq_norm,sub_zero] using hz)
  have hline (r : ℝ) (hr : r ∈ Ioo (-B) B) : (r:ℂ)*z ∈ ball (0:ℂ) R := by
    have hh : |r| * ‖z‖ < R := (lt_div_iff₀ hn).mp (abs_lt.mpr hr)
    simpa only [mem_ball,dist_eq_norm,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs] using hh
  let W : E → E := fun y => z • V y
  have hy (r : ℝ) (hr : r ∈ Ioo (-B) B) :
      HasDerivAt (fun a : ℝ => α ((a:ℂ)*z)) (W (α ((r:ℂ)*z))) r := by
    simpa only [W,Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
      (hD _ (hline r hr)).scomp (h := fun a : ℝ => (a:ℂ)*z) r
        (Complex.ofRealCLM.hasDerivAt.mul_const z)
  have hl (p : E) (hp : p ∈ K) (hpU : p ∈ U) :
      ∃ c : ℝ → E, c 0 = p ∧ ∀ᶠ r in 𝓝 (0:ℝ), c r ∈ K ∧ HasDerivAt c (W (c r)) r := by
    obtain ⟨c,hc0,hc⟩ := hlocal p hp hpU
    refine ⟨fun r => c ((r:ℂ)*z),by simpa using hc0,?_⟩
    have ht : Tendsto (fun r : ℝ => (r:ℂ)*z) (𝓝 0) (𝓝 (0:ℂ)) := by
      simpa only [Complex.ofReal_zero,zero_mul] using
        (show Continuous (fun r : ℝ => (r:ℂ)*z) from
          Complex.continuous_ofReal.mul continuous_const).continuousAt.tendsto (x := (0:ℝ))
    filter_upwards [ht.eventually hc] with r hr
    refine ⟨hr.1,?_⟩
    simpa only [W,Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
      hr.2.scomp (h := fun a : ℝ => (a:ℂ)*z) r
        (Complex.ofRealCLM.hasDerivAt.mul_const z)
  have hin := relatively_closed_set_ode_invariant W K U hK hl
    (fun r : ℝ => α ((r:ℂ)*z)) (Ioo (-B) B) isOpen_Ioo isPreconnected_Ioo hy
    (fun r hr => (hV _ (hline r hr)).fun_const_smul (c := z))
    (fun r hr => hU _ (hline r hr)) 0 (by constructor <;> linarith) (by simpa using hzero)
    1 (by constructor <;> linarith)
  simpa using hin

end HarperSquare.ProveFlow

