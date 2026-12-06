import HarperSquare.ProveWalk.UpperPhysicalOrientation

/-! Proposition 7.3 Step 3 and Figure 7.1: repeat the displayed
Cauchy--Riemann calculation on the lower boundary, with disk above it,
and carry the negative time slope through the nonzero stopped charts. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.PoissonSteps
open ProveWalk

theorem lower_boundary_speed_negative (w : ℂ → ℂ) (s : ℂ) (c : ℝ) (hc : c≠0)
    (hw : ‖w s‖=1) (hd : HasDerivAt w (-Complex.I*w s/(c:ℂ)) s)
    (hinside : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖w (s+(r:ℂ)*Complex.I)‖<1) : c<0 := by
  have hN : HasDerivAt (fun r : ℝ => ‖w (s+(r:ℂ)*Complex.I)‖^2) (2/c) 0 := by
    convert (boundary_vertical_derivative w s c hd).norm_sq using 1
    simp only [Complex.ofReal_zero,zero_mul,add_zero,real_inner_smul_right,real_inner_self_eq_norm_sq,hw,one_pow]
    ring
  have hn : 2/c≤0 := by
    apply le_of_tendsto hN.tendsto_slope_zero_right
    filter_upwards [hinside,self_mem_nhdsWithin] with r hr hr0
    have hp : 0<r := hr0
    have hs : ‖w (s+(r:ℂ)*Complex.I)‖^2-1≤0 := by nlinarith [norm_nonneg (w (s+(r:ℂ)*Complex.I))]
    simpa only [zero_add,Complex.ofReal_zero,zero_mul,add_zero,hw,one_pow,smul_eq_mul] using
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) hs
  by_contra h
  have hp : 0<c := lt_of_le_of_ne (le_of_not_gt h) hc.symm
  exact not_le_of_gt (div_pos (by norm_num : (0:ℝ)<2) hp) hn

theorem lower_regular_speed_negative {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x|<1) (h : ℝ) (hp : 0<h)
    (hstrip : ∀ t : ℂ, |t.im|<h → AnalyticAt ℂ Γ.w t ∧ ‖Γ.w t‖<1)
    (s : ℂ) (hs : RegularUnitTime Γ s) (hsi : s.im= -h)
    (a : ℝ) (m : Fin (2*f.q)) (ha : Real.sin a≠0)
    (hu : Γ.u s=(rapidity a:ℂ)) (hz : C.z m a=Γ.z s) : C.speed m a<0 := by
  have hua : AnalyticAt ℂ (shiftOrbit Γ s).u 0 := by
    change AnalyticAt ℂ (fun t => Γ.u (t+s)) 0
    exact (analytic_translate_iff Γ.u s 0).mpr (by simpa using hs.2.2.2.2.2.2.1)
  have hza : AnalyticAt ℂ (shiftOrbit Γ s).z 0 := by
    change AnalyticAt ℂ (fun t => Γ.z (t+s)) 0
    exact (analytic_translate_iff Γ.z s 0).mpr (by simpa using hs.2.2.2.2.2.2.2)
  have hi : ((shiftOrbit Γ s).u 0,(shiftOrbit Γ s).z 0)=((rapidity a:ℂ),C.z m a) := by
    change (Γ.u (0+s),Γ.z (0+s))=_
    simp only [zero_add,hu,hz]
  have hD := circuit_multiplier_derivative_zero C hx m a ha (shiftOrbit Γ s) hua hza hi
  have hinside : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖(shiftOrbit Γ s).w (0+(r:ℂ)*Complex.I)‖<1 := by
    have hn : ∀ᶠ r : ℝ in 𝓝[>] 0, r∈Ioo (-h) h :=
      (show ∀ᶠ r : ℝ in 𝓝 0, r∈Ioo (-h) h from isOpen_Ioo.mem_nhds (by constructor <;> linarith)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hn,self_mem_nhdsWithin] with r hr hrpos
    have hr0 : 0<r := hrpos
    have hrhi : r<h := hr.2
    change ‖Γ.w ((0+(r:ℂ)*Complex.I)+s)‖<1
    apply (hstrip _ ?_).2
    simp only [zero_add,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,hsi]
    rw [abs_of_neg (by linarith : r+-h<0)]
    linarith
  have hw0 : ‖(shiftOrbit Γ s).w 0‖=1 := by
    change ‖Γ.w (0+s)‖=1
    simpa only [zero_add] using hs.1
  exact lower_boundary_speed_negative (shiftOrbit Γ s).w 0 (C.speed m a)
    (C.charts m a).2.2.2.1 hw0 hD hinside

theorem lower_physical_decreasing_match {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x|<1) (h : ℝ) (hp : 0<h)
    (hlower : ∀ v : ℝ, ‖Γ.w ((v:ℂ)-(h:ℂ)*Complex.I)‖=1)
    (hstrip : ∀ t : ℂ, |t.im|<h → AnalyticAt ℂ Γ.w t ∧ ‖Γ.w t‖<1) :
    ∃ s : ℂ, ∃ a : ℝ, ∃ m : Fin (2*f.q), s.im= -h ∧ Real.sin a≠0 ∧
      AnalyticAt ℂ (shiftOrbit Γ s).u 0 ∧ AnalyticAt ℂ (shiftOrbit Γ s).z 0 ∧
      ((shiftOrbit Γ s).u 0,(shiftOrbit Γ s).z 0)=((rapidity a:ℂ),C.z m a) ∧
      ∀ k : ℝ, C.speed m k<0 := by
  have hunit : ‖Γ.w (((-h:ℝ):ℂ)*Complex.I)‖=1 := by
    simpa only [Complex.ofReal_zero,zero_sub,Complex.ofReal_neg,neg_mul] using hlower 0
  obtain ⟨r,hr⟩ := physical_line_regular_point C Γ hx (((-h:ℝ):ℂ)*Complex.I) hunit
  let s : ℂ := ((-h:ℝ):ℂ)*Complex.I+r
  have hsi : s.im= -h := by simp [s]
  obtain ⟨a,m,ha,hu,hw,hz⟩ := physical_circuit_matches_unit_point C Γ hx s
    hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2.1 hr.2.2.2.2.2.2.2
  have hneg := lower_regular_speed_negative C Γ hx h hp hstrip s hr hsi a m ha hu hz
  have hsign : ∀ k, C.speed m k<0 := by
    have hh := continuous_nonzero_positive (fun k => -C.speed m k)
      (continuous_iff_continuousAt.mpr fun k => (C.charts m k).2.1.continuousAt.neg)
      (fun k => neg_ne_zero.mpr (C.charts m k).2.2.2.1) a (by linarith)
    intro k; have := hh k; linarith
  refine ⟨s,a,m,hsi,ha,?_,?_,?_,hsign⟩
  · change AnalyticAt ℂ (fun t => Γ.u (t+s)) 0
    exact (analytic_translate_iff Γ.u s 0).mpr (by simpa only [zero_add] using hr.2.2.2.2.2.2.1)
  · change AnalyticAt ℂ (fun t => Γ.z (t+s)) 0
    exact (analytic_translate_iff Γ.z s 0).mpr (by simpa only [zero_add] using hr.2.2.2.2.2.2.2)
  · change (Γ.u (0+s),Γ.z (0+s))=_; simp only [zero_add,hu,hz]

end HarperSquare.PoissonSteps
