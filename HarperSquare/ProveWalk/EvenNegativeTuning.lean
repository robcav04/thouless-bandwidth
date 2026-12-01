import HarperSquare.ProveWalk.EvenPositiveTuning

/-! Proposition 7.3 Step 1, chi*x negative: compose
reciprocity with momentum reversal. This sends A to 1/A, reverses the
level and changes the Cayley sign. The finite exclusion is pulled back
before the positive tuning, so the resulting point is regular. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

def fixedZReciprocity (f : Flux) (z : ℂ) : ℂ := -reciprocityPhase f/z

lemma fixed_z_reciprocity_unit (f : Flux) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖fixedZReciprocity f z‖ = 1 := by
  simp only [fixedZReciprocity,norm_div,norm_neg,hz,div_one,reciprocityPhase]
  simp [phase,Complex.norm_exp]

lemma fixed_z_reciprocity_involution (f : Flux) (z : ℂ) (hz : z ≠ 0) :
    fixedZReciprocity f (fixedZReciprocity f z) = z := by
  have hδ : reciprocityPhase f ≠ 0 := by unfold reciprocityPhase phase; exact Complex.exp_ne_zero _
  unfold fixedZReciprocity
  field_simp [hz,hδ]

lemma imaginary_reciprocal (A : ℝ) :
    -(Complex.I*(A:ℂ))⁻¹ = Complex.I*Complex.ofReal (A⁻¹) := by
  have hI : Complex.I⁻¹ = -Complex.I := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    simp [Complex.I_sq]
  rw [_root_.mul_inv_rev,hI,Complex.ofReal_inv]
  ring

lemma even_negative_fixed_point (f : Flux) (x : ℝ) (hq : Even f.q)
    (hx : 0 < |x| ∧ |x| < 1) (hχx : chi f*x < 0) :
    ∃ A : ℝ, 0 < A ∧ A < 1 ∧ ∃ z : ℂ, ‖z‖ = 1 ∧
      D f (Complex.I*(A:ℂ)) z = (4*x:ℂ) ∧ Dtheta f (Complex.I*(A:ℂ)) z ≠ 0 := by
  obtain ⟨bad,hbad⟩ := exists_finite_critical_z f x hx.2
  have hxneg : 0 < |-x| ∧ |-x| < 1 := by simpa only [abs_neg] using hx
  have hχneg : 0 < chi f*(-x) := by nlinarith [hχx]
  obtain ⟨A,hA,z,hz,hzbad,hlevel,hθ⟩ := even_positive_fixed_point f (-x) hq hxneg hχneg
    (bad.image (fixedZReciprocity f))
  have hAp : 0 < A := lt_trans (by norm_num) hA
  have hzn : z ≠ 0 := by intro he; rw [he,norm_zero] at hz; norm_num at hz
  have hUn : Complex.I*(A:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hAp.ne')
  let B : ℝ := A⁻¹
  let ζ : ℂ := fixedZReciprocity f z
  have hBp : 0 < B := inv_pos.mpr hAp
  have hB1 : B < 1 := (inv_lt_one₀ hAp).mpr hA
  have hζ : ‖ζ‖ = 1 := fixed_z_reciprocity_unit f z hz
  have hζn : ζ ≠ 0 := by intro he; rw [he,norm_zero] at hζ; norm_num at hζ
  have hζbad : ζ ∉ bad := by
    intro he
    apply hzbad
    exact Finset.mem_image.mpr ⟨ζ,he,fixed_z_reciprocity_involution f z hzn⟩
  have hRec := (prop7_reciprocity f (Complex.I*(A:ℂ)) z hUn hzn).1
  have hLevelNew : D f (Complex.I*(B:ℂ)) ζ = (4*x:ℂ) := by
    change D f (Complex.I*Complex.ofReal (A⁻¹)) (-reciprocityPhase f/z) = _
    rw [← imaginary_reciprocal A,neg_div,prop7_negate_trace,hRec,hlevel]
    push_cast
    ring
  have hUnew : Complex.I*(B:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hBp.ne')
  have hOff := nonzero_level_off_channels f x hx.1 (Complex.I*(B:ℂ)) ζ hUnew hζn hLevelNew
  exact ⟨B,hBp,hB1,ζ,hζ,hLevelNew,hbad _ _ hUnew hζn hOff hLevelNew hζbad⟩

end HarperSquare.ProveWalk
