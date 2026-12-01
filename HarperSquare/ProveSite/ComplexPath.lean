import HarperSquare.Energy
import HarperSquare.ProveSite.Path

/-! Lemma 2.2, Step 1, over complex amplitudes. The corner minor is
triangular at complex energy as well. The real residue identity already
proved for the path is homogeneous in the eigenmode; applying it to real
and imaginary parts gives the same endpoint probabilities for any complex
normalized mode. -/
noncomputable section
open Matrix Polynomial
namespace HarperSquare.ProveSite

theorem complex_path_corners (f : Flux) (E : ℂ) :
    let A := E • (1 : Block f) - (openPath f).map (algebraMap ℝ ℂ)
    A.adjugate (firstSite f) (lastSite f) = (f.q:ℂ) ∧
      A.adjugate (lastSite f) (firstSite f) = (f.q:ℂ) := by
  have hm : (openPath f).map (algebraMap ℝ ℂ) =
      chain f.q (fun j => (chord f j:ℂ)) := by
    ext i j
    simp only [Matrix.map_apply, openPath, chain]
    split_ifs <;> simp
  have hp : (∏ j ∈ Finset.range (f.q-1), (chord f (j+1):ℂ)) = (f.q:ℂ) := by
    exact_mod_cast prop1_chord_product f
  have hc : (E • (1 : Block f) - (openPath f).map (algebraMap ℝ ℂ)).adjugate
      (firstSite f) (lastSite f) = (f.q:ℂ) := by
    rw [hm]
    exact (chain_corner_all f.q f.q_pos (fun j => (chord f j:ℂ)) E).trans hp
  have hs : (E • (1 : Block f) - (openPath f).map (algebraMap ℝ ℂ)).IsSymm :=
    (Matrix.isSymm_one.smul E).sub ((openPath_hermitian f).isSymm.map _)
  exact ⟨hc, (hs.adjugate.apply (firstSite f) (lastSite f)).trans hc⟩

theorem real_path_endpoint_homogeneous (f : Flux) (E : ℝ)
    (hE : (P f).eval E = 0) (v : Fin f.q → ℝ)
    (hv : (openPath f).mulVec v = E • v) :
    (v (firstSite f))^2 = rootWeight f E * ∑ j, (v j)^2 ∧
      (v (lastSite f))^2 = rootWeight f E * ∑ j, (v j)^2 := by
  let S : ℝ := ∑ j, (v j)^2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hzero : S = 0
  · have hvzero : v = 0 := by
      funext i
      have hi : (v i)^2 ≤ S := Finset.single_le_sum
        (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      have hh : (v i)^2 = 0 := le_antisymm (hzero ▸ hi) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hh
    simp [hvzero]
  · let c := Real.sqrt S
    have hc : c^2 = S := Real.sq_sqrt hS
    have hc0 : c ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hS (Ne.symm hzero))).ne'
    let w : Fin f.q → ℝ := fun j => v j / c
    have hw : (openPath f).mulVec w = E • w := by
      have heq : w = c⁻¹ • v := by ext j; simp [w, div_eq_mul_inv, mul_comm]
      rw [heq, Matrix.mulVec_smul, hv, smul_comm]
    have hn : ∑ j, (w j)^2 = 1 := by
      simp only [w, div_pow, ← Finset.sum_div]
      change S/c^2 = 1
      rw [hc, div_self hzero]
    obtain ⟨ha,hb⟩ := prop1_end_probability f E hE w hw hn
    have ha' := congrArg (fun r : ℝ => r*c^2) ha
    have hb' := congrArg (fun r : ℝ => r*c^2) hb
    simp only [w, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hc0)] at ha' hb'
    exact ⟨by simpa only [hc] using ha', by simpa only [hc] using hb'⟩

theorem complex_path_endpoint_probabilities (f : Flux) (E : ℝ)
    (hE : (P f).eval E = 0) (ψ : Fin f.q → ℂ)
    (hψ : ((openPath f).map (algebraMap ℝ ℂ)).mulVec ψ = (E:ℂ) • ψ)
    (hn : ∑ j, ‖ψ j‖^2 = 1) :
    ‖ψ (firstSite f)‖^2 = rootWeight f E ∧
      ‖ψ (lastSite f)‖^2 = rootWeight f E := by
  let a : Fin f.q → ℝ := fun j => (ψ j).re
  let b : Fin f.q → ℝ := fun j => (ψ j).im
  have ha : (openPath f).mulVec a = E • a := by
    funext i
    have hh := congrArg Complex.re (congrFun hψ i)
    simpa [Matrix.mulVec, dotProduct, a, Complex.mul_re] using hh
  have hb : (openPath f).mulVec b = E • b := by
    funext i
    have hh := congrArg Complex.im (congrFun hψ i)
    simpa [Matrix.mulVec, dotProduct, b, Complex.mul_im] using hh
  have hab (j : Fin f.q) : ‖ψ j‖^2 = (a j)^2+(b j)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [a, b, pow_two]
  simp_rw [hab, Finset.sum_add_distrib] at hn
  obtain ⟨ha0,ha1⟩ := real_path_endpoint_homogeneous f E hE a ha
  obtain ⟨hb0,hb1⟩ := real_path_endpoint_homogeneous f E hE b hb
  constructor
  · rw [hab, ha0, hb0, ← mul_add, hn, mul_one]
  · rw [hab, ha1, hb1, ← mul_add, hn, mul_one]

end HarperSquare.ProveSite
