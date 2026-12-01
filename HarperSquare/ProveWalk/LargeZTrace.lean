import HarperSquare.ProveWalk.MatrixScalingLimits

/-! Proposition 7.3 Step 1, odd tuning: after division
by the large real z-radius, the cleared rows tend to a single diagonal
entry. The finite product retains its exact leading trace. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Matrix
namespace HarperSquare.ProveWalk

def largeZRow (f : Flux) (u ζ : ℂ) (j : ℕ) (v : ℂ) : Mat₂ ℂ :=
  !![(u+u⁻¹)/ζ*v^2, (u-omega f^j*(-1)/u)*v;
     (u-(omega f^j*(-1))⁻¹/u)*v, (u+u⁻¹)*ζ]

lemma largeZRow_scaling (f : Flux) (u ζ A : ℂ) (hζ : ζ ≠ 0) (hA : A ≠ 0) (j : ℕ) :
    A⁻¹ • Frow f u (ζ*A) (-1) j = largeZRow f u ζ j A⁻¹ := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [largeZRow,Frow,rowOver,Matrix.smul_apply] <;>
    field_simp [hζ,hA] <;> ring

lemma largeZRow_zero (f : Flux) (u ζ : ℂ) (j : ℕ) :
    largeZRow f u ζ j 0 = Matrix.diagonal ![(0:ℂ),(u+u⁻¹)*ζ] := by
  ext i l
  fin_cases i <;> fin_cases l <;> simp [largeZRow]

lemma large_z_trace_limit (f : Flux) (u ζ : ℂ) (hζ : ζ ≠ 0) :
    Tendsto (fun A : ℝ => ((A:ℂ)^f.q)⁻¹*D f u (ζ*(A:ℂ))) atTop
      (𝓝 (((u+u⁻¹)*ζ)^f.q)) := by
  let Arow : ℕ → ℝ → Mat₂ ℂ := fun j A => (A:ℂ)⁻¹ • Frow f u (ζ*(A:ℂ)) (-1) j
  let B : ℕ → Mat₂ ℂ := fun j => largeZRow f u ζ j 0
  have hAn : ∀ᶠ A : ℝ in atTop, (A:ℂ) ≠ 0 :=
    (eventually_gt_atTop (0:ℝ)).mono (fun A hA => Complex.ofReal_ne_zero.mpr (ne_of_gt hA))
  have hrows : ∀ j i l, Tendsto (fun A : ℝ => Arow j A i l) atTop (𝓝 (B j i l)) := by
    intro j i l
    have hc : Continuous (fun v : ℂ => largeZRow f u ζ j v i l) := by
      fin_cases i <;> fin_cases l <;> simp only [largeZRow] <;> fun_prop
    have hh := hc.continuousAt.tendsto.comp complex_inv_atTop_zero
    apply hh.congr'
    filter_upwards [hAn] with A hA
    exact (congrArg (fun M : Mat₂ ℂ => M i l) (largeZRow_scaling f u ζ A hζ hA j)).symm
  have hmatrix := ordered_entry_limit atTop Arow B hrows f.q
  have htrace : Tendsto (fun A : ℝ => (ordered (fun j => Arow j A) f.q).trace) atTop
      (𝓝 ((ordered B f.q).trace)) := by
    simpa only [Matrix.trace_fin_two] using (hmatrix 0 0).add (hmatrix 1 1)
  have hB : B = (fun _ => Matrix.diagonal ![(0:ℂ),(u+u⁻¹)*ζ]) := by
    funext j
    exact largeZRow_zero f u ζ j
  rw [hB,ordered_diagonal_trace _ _ f.q_pos] at htrace
  have he (A : ℝ) : (ordered (fun j => Arow j A) f.q).trace = ((A:ℂ)^f.q)⁻¹*D f u (ζ*(A:ℂ)) := by
    change (ordered (fun j => (A:ℂ)⁻¹ • Frow f u (ζ*(A:ℂ)) (-1) j) f.q).trace = _
    rw [ordered_scaled_trace]
    simp only [Arow,inv_pow,D,transfer]
  simpa only [he] using htrace

end HarperSquare.ProveWalk
