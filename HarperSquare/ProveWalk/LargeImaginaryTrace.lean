import HarperSquare.ProveWalk.MatrixScalingLimits

/-! Proposition 7.3 Step 1, even tuning: dividing each
cleared row by u=iA gives the rank-one matrix with trace z+1/z.
The finite-product limit is therefore i^q*(z+1/z)^q after scaling by A^q. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Matrix
namespace HarperSquare.ProveWalk

def largeURow (f : Flux) (z : ℂ) (j : ℕ) (v : ℂ) : Mat₂ ℂ :=
  !![(1+v^2)/z, 1-omega f^j*(-1)*v^2;
     1-(omega f^j*(-1))⁻¹*v^2, (1+v^2)*z]

lemma largeURow_scaling (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) (j : ℕ) :
    u⁻¹ • Frow f u z (-1) j = largeURow f z j u⁻¹ := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [largeURow,Frow,rowOver,Matrix.smul_apply] <;>
    field_simp [hu,hz] <;> ring

lemma largeURow_zero (f : Flux) (z : ℂ) (j : ℕ) : largeURow f z j 0 = leadingRankOne z := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [largeURow,leadingRankOne,one_div]

lemma large_imaginary_scaled_trace_limit (f : Flux) (z : ℂ) (hz : z ≠ 0) :
    Tendsto (fun A : ℝ => ((Complex.I*(A:ℂ))^f.q)⁻¹*D f (Complex.I*(A:ℂ)) z) atTop
      (𝓝 ((z+z⁻¹)^f.q)) := by
  let U : ℝ → ℂ := fun A => Complex.I*(A:ℂ)
  let Arow : ℕ → ℝ → Mat₂ ℂ := fun j A => (U A)⁻¹ • Frow f (U A) z (-1) j
  let B : ℕ → Mat₂ ℂ := fun j => largeURow f z j 0
  have hUn : ∀ᶠ A : ℝ in atTop, U A ≠ 0 :=
    (eventually_gt_atTop (0:ℝ)).mono (fun A hA => mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hA)))
  have hInvU : Tendsto (fun A : ℝ => (U A)⁻¹) atTop (𝓝 (0:ℂ)) := by
    simpa only [U,_root_.mul_inv_rev,mul_zero,zero_mul] using complex_inv_atTop_zero.mul_const Complex.I⁻¹
  have hrows : ∀ j i l, Tendsto (fun A : ℝ => Arow j A i l) atTop (𝓝 (B j i l)) := by
    intro j i l
    have hc : Continuous (fun v : ℂ => largeURow f z j v i l) := by
      fin_cases i <;> fin_cases l <;> simp only [largeURow] <;> fun_prop
    have hh := hc.continuousAt.tendsto.comp hInvU
    apply hh.congr'
    filter_upwards [hUn] with A hA
    exact (congrArg (fun M : Mat₂ ℂ => M i l) (largeURow_scaling f (U A) z hA hz j)).symm
  have hmatrix := ordered_entry_limit atTop Arow B hrows f.q
  have htrace : Tendsto (fun A : ℝ => (ordered (fun j => Arow j A) f.q).trace) atTop
      (𝓝 ((ordered B f.q).trace)) := by
    simpa only [Matrix.trace_fin_two] using (hmatrix 0 0).add (hmatrix 1 1)
  have hB : B = (fun _ => leadingRankOne z) := by funext j; exact largeURow_zero f z j
  rw [hB,ordered_rank_one_trace z hz _ f.q_pos] at htrace
  have he (A : ℝ) : (ordered (fun j => Arow j A) f.q).trace = (U A^f.q)⁻¹*D f (U A) z := by
    change (ordered (fun j => (U A)⁻¹ • Frow f (U A) z (-1) j) f.q).trace = _
    rw [ordered_scaled_trace]
    simp only [inv_pow,D,transfer]
  simpa only [he,U] using htrace

lemma large_imaginary_trace_limit (f : Flux) (z : ℂ) (hz : z ≠ 0) :
    Tendsto (fun A : ℝ => ((A:ℂ)^f.q)⁻¹*D f (Complex.I*(A:ℂ)) z) atTop
      (𝓝 (Complex.I^f.q*(z+z⁻¹)^f.q)) := by
  have hh := (large_imaginary_scaled_trace_limit f z hz).const_mul (Complex.I^f.q)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
  have hAc : (A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hA)
  rw [mul_pow,_root_.mul_inv_rev]
  field_simp [hAc,Complex.I_ne_zero]

end HarperSquare.ProveWalk
