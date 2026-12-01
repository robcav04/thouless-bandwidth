import HarperSquare.WalkSteps.TickExponential

/-! §3.1: the symmetric and antisymmetric orthogonal projectors.
All identities are the block algebra of a Hermitian involution. -/
noncomputable section
open Matrix
namespace HarperSquare.WalkSteps

lemma polarisation_algebra {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℂ) (hS : S.conjTranspose=S) (hSS : S*S=1) :
    let p := (1/2:ℂ) • (1+S)
    let m := (1/2:ℂ) • (1-S)
    p.conjTranspose=p ∧ m.conjTranspose=m ∧ p*p=p ∧ m*m=m ∧
      p*m=0 ∧ m*p=0 ∧ p+m=1 ∧ S*p=p ∧ S*m= -m := by
  dsimp only
  have hp : ((1/2:ℂ) • (1+S)).conjTranspose=(1/2:ℂ) • (1+S) := by
    simp [conjTranspose_smul, conjTranspose_add, hS]
  have hm : ((1/2:ℂ) • (1-S)).conjTranspose=(1/2:ℂ) • (1-S) := by
    simp [conjTranspose_smul, conjTranspose_sub, hS]
  refine ⟨hp,hm,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, hSS]
    module

end HarperSquare.WalkSteps
