import HarperSquare.ProveWalk.ComplexRapidity

/-! Proposition 6.5, Step 2: the analytic rapidity coordinate
on the shifted momentum turn has the continued physical derivative. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma control_hasDerivAt (v : ℂ) (hv : v ≠ 1) :
    HasDerivAt control (2*Complex.I/(1-v)^2) v := by
  have hd : 1-v ≠ 0 := sub_ne_zero.mpr hv.symm
  have hn := (hasDerivAt_const v Complex.I).mul
    ((hasDerivAt_const v (1:ℂ)).add (hasDerivAt_id v))
  have he := hn.div ((hasDerivAt_const v (1:ℂ)).sub (hasDerivAt_id v)) hd
  change HasDerivAt (fun z : ℂ => Complex.I*(1+z)/(1-z)) (2*Complex.I/(1-v)^2) v
  convert he using 1 <;> first
    | rfl
    | (simp only [Pi.mul_apply,Pi.add_apply,Pi.div_apply,Pi.sub_apply,id_eq];
        field_simp [hd]; ring)

lemma complexRapidity_hasDerivAt (w : ℂ) (hw : w.im ≠ 0) :
    HasDerivAt complexRapidity (-complexRapidity w*r (complexRapidity w)/2) w := by
  have hn := complexMomentum_nonstops w hw
  have hminus : 1-complexMomentum w ≠ 0 := sub_ne_zero.mpr hn.1.symm
  have hplus : 1+complexMomentum w ≠ 0 := by intro he; apply hn.2; linear_combination he
  have hden : 1-complexMomentum w^2 ≠ 0 := by
    rw [show 1-complexMomentum w^2 = (1-complexMomentum w)*(1+complexMomentum w) by ring]
    exact mul_ne_zero hminus hplus
  have he := (control_hasDerivAt (complexMomentum w) hn.1).comp w (complexMomentum_hasDerivAt w)
  change HasDerivAt (control ∘ complexMomentum) (-complexRapidity w*r (complexRapidity w)/2) w
  convert he using 1
  rw [complexRapidity,LayerProofs.r_control _ hn.1 hn.2]
  unfold control
  field_simp [hminus,hplus,hden] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

end HarperSquare.ProveWalk
