import HarperSquare.ProveExamples.Elementary

noncomputable section
open scoped ComplexConjugate
open Polynomial Matrix
namespace HarperSquare.ProveExamples

def twoFifths : Flux := ⟨2,5,by decide,by decide,by decide⟩

/-- Remark 8.5: the two chord squares, and their reflected partners. -/
theorem fifth_bonds :
    (chord twoFifths 1)^2=(5+Real.sqrt 5)/2 ∧
    (chord twoFifths 4)^2=(5+Real.sqrt 5)/2 ∧
    (chord twoFifths 2)^2=(5-Real.sqrt 5)/2 ∧
    (chord twoFifths 3)^2=(5-Real.sqrt 5)/2 := by
  have hw : omega twoFifths=phase (4*Real.pi/5) := by
    unfold omega frequency twoFifths
    congr 1
    norm_num
    ring
  have hs (j : ℕ) : (chord twoFifths j)^2=2-2*Real.cos ((j:ℝ)*(4*Real.pi/5)) := by
    rw [chord,hw,← ExampleProofs.phase_nat,← Complex.normSq_eq_norm_sq,Complex.normSq_sub]
    have hn : ‖phase ((j:ℝ)*(4*Real.pi/5))‖=1 := by rw [phase,Complex.norm_exp]; simp [Complex.mul_re]
    have hr : (phase ((j:ℝ)*(4*Real.pi/5))).re=Real.cos ((j:ℝ)*(4*Real.pi/5)) := by
      rw [LayerProofs.phase_real_imag]
      simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    simp [Complex.normSq_eq_norm_sq,hn,hr]
    ring
  have hroot := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have h1 : (chord twoFifths 1)^2=(5+Real.sqrt 5)/2 := by
    rw [hs]
    norm_num only [Nat.cast_one,one_mul]
    rw [show 4*Real.pi/5=Real.pi-Real.pi/5 by ring,Real.cos_pi_sub,Real.cos_pi_div_five]
    ring
  have h2 : (chord twoFifths 2)^2=(5-Real.sqrt 5)/2 := by
    rw [hs]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(4*Real.pi/5)=2*Real.pi-2*(Real.pi/5) by ring,Real.cos_two_pi_sub,
      Real.cos_two_mul,Real.cos_pi_div_five]
    nlinarith [hroot]
  have hr1 : chord twoFifths 1=chord twoFifths 4 := by
    simpa [twoFifths] using prop1_chord_reflection twoFifths 1 (by decide) (by decide)
  have hr2 : chord twoFifths 2=chord twoFifths 3 := by
    simpa [twoFifths] using prop1_chord_reflection twoFifths 2 (by decide) (by decide)
  exact ⟨h1,hr1 ▸ h1,h2,hr2 ▸ h2⟩

/-- The cut-path characteristic calculation in Remark 8.5. -/
theorem five_path_trace (w : ℕ → ℂ) (hw : w 0=0) (E : ℂ) :
    (ordered (StopProofs.pathRow w E) 5).trace =
      E^5-(w 1^2+w 2^2+w 3^2+w 4^2)*E^3+
        (w 1^2*w 3^2+w 1^2*w 4^2+w 2^2*w 4^2)*E := by
  have h1 : StopProofs.pathTrace w E 1=E := by
    simp [StopProofs.pathTrace,ordered,StopProofs.pathRow,Matrix.trace,Fin.sum_univ_two,hw]
  change StopProofs.pathTrace w E 5 = _
  rw [show 5=3+2 from rfl,StopProofs.pathTrace_recurrence w hw,
    show 3+1=2+2 from rfl,StopProofs.pathTrace_recurrence w hw,
    show 2+1=1+2 from rfl,StopProofs.pathTrace_recurrence w hw,
    show 1+1=0+2 from rfl,StopProofs.pathTrace_recurrence w hw,h1]
  simp only [StopProofs.pathTrace_zero]
  norm_num
  ring

theorem fifth_polynomial : P twoFifths=X^5-C 10*X^3+C (5/2*(7+Real.sqrt 5))*X := by
  apply Polynomial.funext
  intro E
  apply Complex.ofReal_injective
  have hw : (fun j => (chord twoFifths j:ℂ)) 0=0 := by simp [chord]
  have hh := StopProofs.harper_pathTrace twoFifths (E:ℂ)
  rw [show twoFifths.q=5 from rfl] at hh
  rw [five_path_trace _ hw] at hh
  have heval : ((P twoFifths).map Complex.ofRealHom).eval (E:ℂ)=(((P twoFifths).eval E:ℝ):ℂ) :=
    Polynomial.eval_map_apply (p:=P twoFifths) Complex.ofRealHom E
  rw [heval] at hh
  rw [← hh]
  simp only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X]
  have h1 : (chord twoFifths 1:ℂ)^2=((5+Real.sqrt 5)/2:ℝ) := by exact_mod_cast fifth_bonds.1
  have h4 : (chord twoFifths 4:ℂ)^2=((5+Real.sqrt 5)/2:ℝ) := by exact_mod_cast fifth_bonds.2.1
  have h2 : (chord twoFifths 2:ℂ)^2=((5-Real.sqrt 5)/2:ℝ) := by exact_mod_cast fifth_bonds.2.2.1
  have h3 : (chord twoFifths 3:ℂ)^2=((5-Real.sqrt 5)/2:ℝ) := by exact_mod_cast fifth_bonds.2.2.2
  rw [h1,h2,h3,h4]
  have hs : (Real.sqrt 5:ℂ)^2=5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  push_cast
  linear_combination -(E:ℂ)*hs/4

end HarperSquare.ProveExamples
