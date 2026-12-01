import HarperSquare.ProveEdges.TiedGauge

noncomputable section
open scoped ComplexConjugate InnerProductSpace
open Matrix Module
namespace HarperSquare.ProveEdges

/-- Decreasingly ordered energies of the tied block, in the site gauge
whose variable phase lies on the selected weakest bond. -/
def orderedEnergy (f : Flux) (γ : ℝ) : Fin f.q → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (firstBlock_hermitian f γ)).eigenvalues (by simp)

lemma firstForward_change (f : Flux) (hq : 1 < f.q) (γ₁ γ₂ : ℝ) :
    firstForward f γ₂-firstForward f γ₁ =
      ((1+tiedY f)*(phase γ₂-phase γ₁)) •
        Matrix.vecMulVec (Pi.single (firstSite f) (1:ℂ))
          (Pi.single (⟨1,hq⟩ : Fin f.q) (1:ℂ)) := by
  classical
  ext i j
  by_cases hi : i = firstSite f
  · subst i
    by_cases hj : j = (⟨1,hq⟩ : Fin f.q)
    · subst j
      simp [firstForward, firstSite, Nat.mod_eq_of_lt hq, Matrix.vecMulVec]
      <;> ring
    · have hj1 : j.val ≠ 1 := by intro h; exact hj (Fin.ext h)
      simp [firstForward, firstSite, Nat.mod_eq_of_lt hq, hj1, hj, Matrix.vecMulVec]
  · have hi0 : i.val ≠ 0 := by intro h; exact hi (Fin.ext h)
    simp [firstForward, hi0, hi, Matrix.vecMulVec]

/-- The Hermitian difference has only the changed bond and its adjoint,
including the shared off-diagonal entry at q=2. -/
lemma firstBlock_change (f : Flux) (hq : 1 < f.q) (γ₁ γ₂ : ℝ) :
    let δ := (1+tiedY f)*(phase γ₂-phase γ₁)
    let x := Pi.single (firstSite f) (1:ℂ)
    let y := Pi.single (⟨1,hq⟩ : Fin f.q) (1:ℂ)
    firstBlock f γ₂-firstBlock f γ₁ =
      δ • Matrix.vecMulVec x (star y)+star δ • Matrix.vecMulVec y (star x) := by
  classical
  dsimp only
  have hforward := firstForward_change f hq γ₁ γ₂
  have hH : firstBlock f γ₂-firstBlock f γ₁ =
      (firstForward f γ₂-firstForward f γ₁)+
        (firstForward f γ₂-firstForward f γ₁).conjTranspose := by
    rw [firstBlock, firstBlock, Matrix.conjTranspose_sub]
    abel
  rw [hH, hforward]
  have hstar (i : Fin f.q) : star (Pi.single i (1:ℂ) : Fin f.q → ℂ) =
      (Pi.single i (1:ℂ) : Fin f.q → ℂ) := by
    ext j
    by_cases h : j = i <;> simp [Pi.single_apply, h]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_vecMulVec]
  simp only [hstar]

/-- Proposition 9.5's summed eigenvalue-motion estimate, obtained from
Weyl's rankwise inequalities and the positive/negative parts of one bond. -/
lemma orderedEnergy_motion (f : Flux) (hq : 1 < f.q) (γ₁ γ₂ : ℝ) :
    (∑ i, |orderedEnergy f γ₂ i-orderedEnergy f γ₁ i|) ≤
      2*‖1+tiedY f‖*‖phase γ₂-phase γ₁‖ := by
  classical
  let x : EuclideanSpace ℂ (Fin f.q) := EuclideanSpace.single (firstSite f) 1
  let y : EuclideanSpace ℂ (Fin f.q) := EuclideanSpace.single ⟨1,hq⟩ 1
  let δ := (1+tiedY f)*(phase γ₂-phase γ₁)
  have hxy : ⟪x,y⟫_ℂ = 0 := by
    have hn : firstSite f ≠ (⟨1,hq⟩ : Fin f.q) := by
      intro h
      have := congrArg Fin.val h
      simp [firstSite] at this
    simp [x, y, EuclideanSpace.inner_single_left, hn]
  have hmap (u v : EuclideanSpace ℂ (Fin f.q)) :
      Matrix.toEuclideanLin (Matrix.vecMulVec u (star v)) =
        (InnerProductSpace.rankOne ℂ u v).toLinearMap := by
    apply Matrix.toEuclideanLin.symm.injective
    simp [InnerProductSpace.symm_toEuclideanLin_rankOne]
  have hchange : Matrix.toEuclideanLin (firstBlock f γ₂)-
      Matrix.toEuclideanLin (firstBlock f γ₁) =
      δ • (InnerProductSpace.rankOne ℂ x y).toLinearMap+
        star δ • (InnerProductSpace.rankOne ℂ y x).toLinearMap := by
    rw [← map_sub, firstBlock_change f hq γ₁ γ₂, map_add, map_smul, map_smul]
    change δ • Matrix.toEuclideanLin (Matrix.vecMulVec x (star y))+
      star δ • Matrix.toEuclideanLin (Matrix.vecMulVec y (star x)) = _
    rw [hmap, hmap]
  have hh := sum_motion_le_complex_bond
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (firstBlock_hermitian f γ₂))
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (firstBlock_hermitian f γ₁))
    (by simp : finrank ℂ (EuclideanSpace ℂ (Fin f.q)) = f.q)
    x y (by simp [x]) (by simp [y]) hxy (-δ) (by
      have he := congrArg Neg.neg hchange
      simpa only [neg_sub, neg_add, neg_smul, star_neg] using he)
  simpa only [orderedEnergy, norm_neg, δ, norm_mul, mul_assoc, abs_sub_comm] using hh

end HarperSquare.ProveEdges
