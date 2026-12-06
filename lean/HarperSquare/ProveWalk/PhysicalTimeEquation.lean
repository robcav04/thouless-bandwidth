import HarperSquare.ProveWalk.MeanBranches

/-! Proposition 6.5, Step 2: the elapsed-time equation on
the actual increasing physical branches, in the form continued into
complex momentum after clearing denominators. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma increasing_branch_time_equation (f : Flux) (t : ℝ) (ht : |t| < 4)
    (C : IncreasingBranches f t) (j : Fin f.q) (k : ℝ) (hk : Real.sin k ≠ 0) :
    (C.speed j k:ℂ)*Dtheta f (rapidity k) (C.z j k) =
      -(2*(f.q:ℂ))*r (rapidity k) := by
  let d : ℝ := (Dtheta f (rapidity k) (C.z j k)).re
  have he : Dtheta f (rapidity k) (C.z j k) = (d:ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using increasing_branch_Dtheta_real f t C j k
  have hne := ((prop6a_simple f k t hk ht).2 (C.z j k)
    (increasing_branch_root f t C j k)).2.2
  have hd : d ≠ 0 := by
    intro hz
    apply hne
    rw [he,hz,Complex.ofReal_zero]
  have hs : C.speed j k = -(4*f.q:ℝ)/Real.sin k*d⁻¹ := by
    rw [C.running_speed j k hk,elapsedSlope,phaseSlope,he]
    simp only [one_div,← Complex.ofReal_inv,Complex.ofReal_re]
  rw [hs,he,StopProofs.rapidity_r k hk]
  push_cast
  field_simp [hk,hd]
  ring

end HarperSquare.ProveWalk
