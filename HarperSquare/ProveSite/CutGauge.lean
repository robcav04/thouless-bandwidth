import HarperSquare.ProveSite.CutBlocks
import HarperSquare.ProveSite.CutSchur
import HarperSquare.ProveSite.Hops

/-! Proposition 5.3: the same site rephasing used for the cut path
changes its directed surviving bonds into the positive lower shift. -/
noncomputable section
open Matrix
namespace HarperSquare.ProveSite

theorem cut_lower_rephasing (f : Flux) :
    ∃ d : Fin f.q → ℂ, (∀ j, ‖d j‖ = 1) ∧
      (diagonal d).conjTranspose*(cutEast f+cutNorth f)*diagonal d =
        lowerPath f.q (fun j => (chord f j:ℂ)) := by
  obtain ⟨d,hd,hM⟩ := cut_rephasing f
  refine ⟨d,hd,?_⟩
  have hM' : (diagonal d).conjTranspose *
      ((cutEast f+cutNorth f)+(cutEast f+cutNorth f).conjTranspose) * diagonal d =
        (openPath f).map (algebraMap ℝ ℂ) := by
    simpa only [conjTranspose_add,add_assoc] using hM
  ext i j
  simp only [diagonal_conjTranspose,diagonal_mul,mul_diagonal]
  by_cases hij : i.val = j.val+1
  · have hji : ¬ j.val = i.val+1 := by omega
    have hs : (cutEast f+cutNorth f) j i=0 := by
      rw [cut_sum_entry,if_neg hji]
    have hm := congrArg (fun A : Block f => A i j) hM'
    simp only [diagonal_conjTranspose,diagonal_mul,mul_diagonal,Matrix.map_apply] at hm
    change star (d i)*((cutEast f+cutNorth f) i j+
      star ((cutEast f+cutNorth f) j i))*d j =
        (algebraMap ℝ ℂ) (openPath f i j) at hm
    rw [hs,star_zero,add_zero] at hm
    change star (d i)*(cutEast f+cutNorth f) i j*d j=
      (if i.val=j.val+1 then (chord f i.val:ℂ) else 0)
    rw [if_pos hij]
    have hp : openPath f i j=chord f i.val := by
      rw [openPath,if_neg hji,if_pos hij]
    rw [hp] at hm
    simpa using hm
  · simp only [cut_sum_entry,if_neg hij,mul_zero,zero_mul,lowerPath]

theorem weighted_adjoint_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (w v : ι → ℂ) :
    (RowProofs.weightedPermutation σ w).conjTranspose *
      RowProofs.weightedPermutation σ v = diagonal (fun i => star (w i)*v i) := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (σ i)]
  · by_cases hij : i=j
    · subst j
      simp [RowProofs.weightedPermutation,conjTranspose_apply]
    · simp [RowProofs.weightedPermutation,conjTranspose_apply,hij]
  · intro b _ hb
    simp [RowProofs.weightedPermutation,conjTranspose_apply,hb]
  · simp

theorem weighted_mul_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (w v : ι → ℂ) :
    RowProofs.weightedPermutation σ w *
      (RowProofs.weightedPermutation σ v).conjTranspose =
        diagonal (fun i => w (σ.symm i)*star (v (σ.symm i))) := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (σ.symm i)]
  · by_cases hij : i=j
    · subst j
      simp [RowProofs.weightedPermutation,conjTranspose_apply]
    · simp [RowProofs.weightedPermutation,conjTranspose_apply,hij,Ne.symm hij]
  · intro b _ hb
    have hn : i ≠ σ b := by
      intro he
      apply hb
      exact ((congrArg σ.symm he).trans (σ.symm_apply_apply b)).symm
    simp [RowProofs.weightedPermutation,conjTranspose_apply,hn]
  · simp

theorem cut_backward_diagonal (f : Flux) :
    (cutEast f).conjTranspose*cutNorth f =
      diagonal (fun j => -omega f^(-((j.val:ℤ)+1))) := by
  rw [RowProofs.cutEast_weighted,RowProofs.cutNorth_weighted,weighted_adjoint_mul]
  simp

theorem cut_forward_diagonal (f : Flux) :
    cutEast f*(cutNorth f).conjTranspose =
      diagonal (fun j => -omega f^j.val) := by
  rw [RowProofs.cutEast_weighted,RowProofs.cutNorth_weighted,weighted_mul_adjoint]
  congr 1
  funext i
  let j := (finRotate f.q).symm i
  have hr : (j.val+1)%f.q = i.val := by
    rw [← RowProofs.rotate_val]
    exact congrArg Fin.val ((finRotate f.q).apply_symm_apply i)
  have hc : star (omega f^(-((j.val:ℤ)+1))) = omega f^(j.val+1) := by
    rw [_root_.zpow_neg,star_inv₀]
    have he : (j.val:ℤ)+1 = ((j.val+1:ℕ):ℤ) := by omega
    rw [he,zpow_natCast,RowProofs.star_eq_inv_of_norm_one _ (by
      simp [norm_pow,ProveSite.omega_norm_one]),inv_inv]
  change (1:ℂ) * star (-omega f^(-((j.val:ℤ)+1))) = _
  rw [one_mul,star_neg,hc]
  congr 1
  by_cases hj : j.val+1 < f.q
  · rw [Nat.mod_eq_of_lt hj] at hr
    rw [hr]
  · have he : j.val+1 = f.q := by have := j.isLt; omega
    have hi : i.val = 0 := by simpa only [he,Nat.mod_self] using hr.symm
    rw [he,hi,(omega_primitive f).pow_eq_one,pow_zero]

end HarperSquare.ProveSite





