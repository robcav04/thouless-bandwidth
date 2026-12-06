import HarperSquare.ProveSite.Rephasing
import HarperSquare.Clock

/-! Proposition 5.3, Step 2: the literal forward endpoint row of the
cut tick equates the two channel moduli at site zero. This retains the
specified forward endpoint throughout the calibration. -/
noncomputable section
open scoped ComplexConjugate
open Matrix Polynomial
namespace HarperSquare.ProveSite

theorem reflecting_forward_row (f : Flux) (k : ℝ) (v : EndVector f) :
    (reflectingTick f k).mulVec v (false,⟨0,f.q_pos⟩) =
      -Complex.I*v (true,⟨0,f.q_pos⟩) := by
  let j : Fin f.q := ⟨f.q-1,by have := f.q_pos; omega⟩
  have hj : j.val+1 = f.q := by dsimp [j]; have := f.q_pos; omega
  have hrot : finRotate f.q j = ⟨0,f.q_pos⟩ := by
    apply Fin.ext
    rw [RowProofs.rotate_val,hj,Nat.mod_self]
  have hy : -omega f^(-((j.val:ℤ)+1)) = -1 := by
    have he : (j.val:ℤ)+1 = (f.q:ℤ) := by exact_mod_cast hj
    rw [he,_root_.zpow_neg,zpow_natCast,(omega_primitive f).pow_eq_one,inv_one]
  have h := (RowProofs.cut_local_action f k v j).1
  rw [hrot,hy] at h
  have ht : (Real.cos (k/2):ℂ)^2+(Real.sin (k/2):ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (k/2)
  have h00 : RowProofs.localPulse k (-1) 0 0 = 1 := by
    change (Real.cos (k/2):ℂ)^2-(Real.sin (k/2):ℂ)^2/(-1) = 1
    rw [div_neg,div_one,sub_neg_eq_add]
    exact ht
  have h01 : RowProofs.localPulse k (-1) 0 1 = 0 := by
    change Complex.I*(Real.cos (k/2):ℂ)*(Real.sin (k/2):ℂ)*(1+(-1)) = 0
    ring
  simpa only [h00,h01,one_mul,zero_mul,add_zero] using h

theorem normalized_end_eigenroot (f : Flux) (k : ℝ) (ζ : ℂ) (ψ : EndVector f)
    (hψ : (reflectingTick f k).mulVec ψ = ζ • ψ)
    (hn : ∑ j, ‖ψ j‖^2 = 1) :
    (reflectingTick f k).charpoly.eval ζ = 0 ∧ ‖ζ‖ = 1 := by
  have hne : ψ ≠ 0 := by intro hz; simp [hz] at hn
  have hr : (reflectingTick f k).charpoly.eval ζ = 0 := by
    rw [← Matrix.charpoly_toLin']
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ ζ).mp
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hψ,hne⟩)
  exact ⟨hr,RowProofs.unitary_root_norm _ (RowProofs.reflecting_unitary f k) ζ hr⟩

theorem forward_backward_probability (f : Flux) (k : ℝ) (ζ : ℂ) (ψ : EndVector f)
    (hψ : (reflectingTick f k).mulVec ψ = ζ • ψ)
    (hn : ∑ j, ‖ψ j‖^2 = 1) :
    ‖ψ (false,⟨0,f.q_pos⟩)‖^2 = endProbability f ψ := by
  have hζ := (normalized_end_eigenroot f k ζ ψ hψ hn).2
  have hr := congrFun hψ (false,⟨0,f.q_pos⟩)
  rw [reflecting_forward_row] at hr
  have hnorm := congrArg norm hr
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,norm_neg,Complex.norm_I,
    hζ,one_mul] at hnorm
  have hp : endProbability f ψ = ‖ψ (true,⟨0,f.q_pos⟩)‖^2 := by
    simp [endProbability,drivenEnd,drivenEndIndex]
  rw [hp]
  exact congrArg (fun x : ℝ => x^2) hnorm.symm

end HarperSquare.ProveSite


