import HarperSquare.ProveEdges.HolomorphicContour

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology unitInterval
open MeasureTheory Complex Filter Set
namespace HarperSquare.ProveEdges

def smoothEnergyPath (γ : ℝ → ℂ) (hc : Continuous γ) : Path (γ 0) (γ 1) :=
  ⟨⟨fun t : I => γ t, hc.comp continuous_subtype_val⟩, rfl, rfl⟩

lemma smoothEnergyPath_integral (F : ℂ → ℂ) (γ : ℝ → ℂ) (hc : Continuous γ) :
    (∫ᶜ w in smoothEnergyPath γ hc, complexOneForm F w) =
      ∫ t in (0:ℝ)..1, deriv γ t*F (γ t) := by
  rw [curveIntegral_eq_intervalIntegral_deriv]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with t ht
  have heq : (smoothEnergyPath γ hc).extend =ᶠ[𝓝 t] γ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    rw [Path.extend_apply _ ⟨hu.1.le, hu.2.le⟩]
    rfl
  rw [heq.eq_of_nhds, heq.deriv_eq]
  simp [complexOneForm, mul_comm]

def radialEnergyIntegral (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ᶜ w in Path.segment z Complex.I, complexOneForm F w

/-- Each straight or circular piece of the indented upper contour has
the same normalized primitive at its endpoints. Summing these identities
telescopes around the contour in Proposition 9.2, Step 1. -/
lemma upper_smooth_piece_balance (F : ℂ → ℂ)
    (hF : ∀ w : ℂ, 0 < w.im → AnalyticAt ℂ F w)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 2 γ)
    (hup : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (γ t).im)
    (hc : ContinuousOn F ({w : ℂ | 0 < w.im} ∪ γ '' Icc (0:ℝ) 1)) :
    (∫ t in (0:ℝ)..1, deriv γ t*F (γ t)) =
      radialEnergyIntegral F (γ 0)-radialEnergyIntegral F (γ 1) := by
  let p := smoothEnergyPath γ hγ.continuous
  let q := Path.refl Complex.I
  let φ := ContinuousMap.Homotopy.affine (p:C(I,ℂ)) (q:C(I,ℂ))
  have hpos (s t : I) (hs : 0 < (s:ℝ)) : 0 < (φ (s,t)).im := by
    change 0 < (AffineMap.lineMap (γ t) Complex.I (s:ℝ)).im
    change 0 < ((s:ℝ) • (Complex.I-γ t)+γ t).im
    simp only [Complex.add_im, Complex.sub_im, Complex.smul_im, Complex.I_im,
      smul_eq_mul]
    have hh := mul_nonneg (sub_nonneg.mpr s.2.2) (hup t t.property)
    nlinarith
  have hcφ : ContinuousOn F (Set.range φ) := by
    apply hc.mono
    rintro w ⟨⟨s,t⟩, rfl⟩
    by_cases hs : (s:ℝ) = 0
    · right
      have hs0 : s = 0 := Subtype.ext hs
      subst s
      simpa [φ, p, smoothEnergyPath] using
        Set.mem_image_of_mem γ t.property
    · left
      exact hpos s t (lt_of_le_of_ne s.2.1 (Ne.symm hs))
  let X : ℝ × ℝ → ℂ := fun xy => (1-xy.1) • γ xy.2+xy.1 • Complex.I
  have hX : ContDiff ℝ 2 X := by unfold X; fun_prop
  have hφ : ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ => Set.IccExtend zero_le_one (φ.extend xy.1) xy.2) (Icc 0 1) := by
    apply hX.contDiffOn.congr
    rintro ⟨s,t⟩ hst
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨hst.1.1, hst.2.1⟩
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨hst.1.2, hst.2.2⟩
    lift s to I using hs
    lift t to I using ht
    rw [Set.IccExtend_val, ContinuousMap.Homotopy.extend_apply_coe]
    simp [φ, X, ContinuousMap.Homotopy.affine_apply, AffineMap.lineMap_apply,
      p, q, smoothEnergyPath]
    ring
  have hh := upper_holomorphic_homotopy_balance F hF p q φ
    (fun s hs t ht => hpos s t hs.1) hcφ hφ
  have he0 : φ.evalAt 0 = Path.segment (γ 0) Complex.I := rfl
  have he1 : φ.evalAt 1 = Path.segment (γ 1) Complex.I := rfl
  rw [he0, he1, show (∫ᶜ w in q, complexOneForm F w) = 0 by simp [q]] at hh
  rw [show (∫ᶜ w in p, complexOneForm F w) =
      ∫ t in (0:ℝ)..1, deriv γ t*F (γ t) from smoothEnergyPath_integral F γ hγ.continuous] at hh
  exact eq_sub_iff_add_eq.mpr (by simpa only [zero_add, radialEnergyIntegral] using hh)

end HarperSquare.ProveEdges
