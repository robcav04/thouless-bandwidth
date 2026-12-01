import HarperSquare.ProveWalk.RegularPhysicalLines
import HarperSquare.ProveWalk.CircuitMultiplierDerivative
import HarperSquare.ProveWalk.BoundaryOrientation
import HarperSquare.ProveWalk.CircuitSigns

/-! Proposition 7.3 Step 3: every affine running state
on the upper physical boundary follows the increasing physical circuit.
The Cauchy--Riemann sign propagates across both momentum stops. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma upper_regular_speed_positive {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x| < 1) (h : ℝ) (hpos : 0 < h)
    (hstrip : ∀ t : ℂ, |t.im| < h → AnalyticAt ℂ Γ.w t ∧ ‖Γ.w t‖ < 1)
    (s : ℂ) (hs : RegularUnitTime Γ s) (hsi : s.im = h)
    (a : ℝ) (m : Fin (2*f.q)) (ha : Real.sin a ≠ 0)
    (hu : Γ.u s = (rapidity a:ℂ)) (hz : C.z m a = Γ.z s) : 0 < C.speed m a := by
  have hua : AnalyticAt ℂ (shiftOrbit Γ s).u 0 := by
    change AnalyticAt ℂ (fun t => Γ.u (t+s)) 0
    exact (analytic_translate_iff Γ.u s 0).mpr (by simpa only [zero_add] using hs.2.2.2.2.2.2.1)
  have hza : AnalyticAt ℂ (shiftOrbit Γ s).z 0 := by
    change AnalyticAt ℂ (fun t => Γ.z (t+s)) 0
    exact (analytic_translate_iff Γ.z s 0).mpr (by simpa only [zero_add] using hs.2.2.2.2.2.2.2)
  have hinit : ((shiftOrbit Γ s).u 0,(shiftOrbit Γ s).z 0) = ((rapidity a:ℂ),C.z m a) := by
    change (Γ.u (0+s),Γ.z (0+s)) = _
    simp only [zero_add,hu,hz]
  have hD := circuit_multiplier_derivative_zero C hx m a ha (shiftOrbit Γ s) hua hza hinit
  have hw0 : ‖(shiftOrbit Γ s).w 0‖ = 1 := by
    change ‖Γ.w (0+s)‖ = 1
    simpa only [zero_add] using hs.1
  have hinside : ∀ᶠ r : ℝ in 𝓝[<] 0, ‖(shiftOrbit Γ s).w (0+(r:ℂ)*Complex.I)‖ < 1 := by
    have hnear : Ioo (-h) h ∈ 𝓝 (0:ℝ) := isOpen_Ioo.mem_nhds (by constructor <;> linarith)
    have hnear' : ∀ᶠ r : ℝ in 𝓝[<] 0, r ∈ Ioo (-h) h :=
      (show ∀ᶠ r : ℝ in 𝓝 0, r ∈ Ioo (-h) h from hnear).filter_mono nhdsWithin_le_nhds
    filter_upwards [hnear',self_mem_nhdsWithin] with r hr hrneg
    have hr0 : r < 0 := hrneg
    have hrlo : -h < r := hr.1
    change ‖Γ.w ((0+(r:ℂ)*Complex.I)+s)‖ < 1
    apply (hstrip _ ?_).2
    simp only [zero_add,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,hsi]
    rw [abs_of_pos (by linarith : 0 < r+h)]
    linarith
  exact upper_boundary_speed_positive (shiftOrbit Γ s).w 0 (C.speed m a)
    (C.charts m a).2.2.2.1 hw0 hD hinside

lemma upper_physical_increasing_match {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x| < 1) (h : ℝ) (hpos : 0 < h)
    (hupper : ∀ v : ℝ, ‖Γ.w ((v:ℂ)+(h:ℂ)*Complex.I)‖ = 1)
    (hstrip : ∀ t : ℂ, |t.im| < h → AnalyticAt ℂ Γ.w t ∧ ‖Γ.w t‖ < 1) :
    ∃ s : ℂ, ∃ a : ℝ, ∃ m : Fin (2*f.q), s.im = h ∧ Real.sin a ≠ 0 ∧
      AnalyticAt ℂ (shiftOrbit Γ s).u 0 ∧ AnalyticAt ℂ (shiftOrbit Γ s).z 0 ∧
      (((shiftOrbit Γ s).u 0,(shiftOrbit Γ s).z 0) = ((rapidity a:ℂ),C.z m a)) ∧
      ∀ k : ℝ, 0 < C.speed m k := by
  have hunit : ‖Γ.w ((h:ℂ)*Complex.I)‖ = 1 := by
    simpa only [Complex.ofReal_zero,zero_add] using hupper 0
  obtain ⟨r,hr⟩ := physical_line_regular_point C Γ hx ((h:ℂ)*Complex.I) hunit
  let s : ℂ := (h:ℂ)*Complex.I+r
  have hsi : s.im = h := by simp [s]
  obtain ⟨a,m,ha,hu,hw,hz⟩ := physical_circuit_matches_unit_point C Γ hx s
    hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2
  have hpos0 := upper_regular_speed_positive C Γ hx h hpos hstrip s hr hsi a m ha hu hz
  refine ⟨s,a,m,hsi,ha,?_,?_,?_,C.speed_positive m a hpos0⟩
  · change AnalyticAt ℂ (fun t => Γ.u (t+s)) 0
    exact (analytic_translate_iff Γ.u s 0).mpr (by simpa only [zero_add] using hr.2.2.2.2.2.2.1)
  · change AnalyticAt ℂ (fun t => Γ.z (t+s)) 0
    exact (analytic_translate_iff Γ.z s 0).mpr (by simpa only [zero_add] using hr.2.2.2.2.2.2.2)
  · change (Γ.u (0+s),Γ.z (0+s)) = _
    simp only [zero_add,hu,hz]

end HarperSquare.ProveWalk
