import HarperSquare.ProveWalk.SquareAtlas
import HarperSquare.ProveWalk.QuarticTimeSign

/-! Lemma 6.4(ii): the reciprocal affine coordinate
change carries the actual quartic vector field from one patch to
the other. This is the differential compatibility used when gluing
the local elapsed-time translations. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

def quarticTransition (p : TimePair) : TimePair := (p.1⁻¹,p.2/p.1^2)

lemma quarticTransition_analytic (p : TimePair) (hp : p.1 ≠ 0) :
    AnalyticAt ℂ quarticTransition p :=
  (analyticAt_fst.inv hp).prod (analyticAt_snd.div (analyticAt_fst.pow 2) (pow_ne_zero 2 hp))

lemma quarticTransition_fderiv (p v : TimePair) (hp : p.1 ≠ 0) :
    fderiv ℂ quarticTransition p v =
      (-v.1/p.1^2,v.2/p.1^2-2*p.2*v.1/p.1^3) := by
  let γ : ℂ → TimePair := fun t => (p.1+t*v.1,p.2+t*v.2)
  have hu : HasDerivAt (fun t : ℂ => p.1+t*v.1) v.1 0 := by
    simpa using! ((hasDerivAt_id (0:ℂ)).mul_const v.1).const_add p.1
  have hz : HasDerivAt (fun t : ℂ => p.2+t*v.2) v.2 0 := by
    simpa using! ((hasDerivAt_id (0:ℂ)).mul_const v.2).const_add p.2
  have hγ : HasDerivAt γ v 0 := hu.prodMk hz
  have hγ0 : γ 0 = p := by simp [γ]
  have hA : HasFDerivAt quarticTransition (fderiv ℂ quarticTransition p) (γ 0) := by
    rw [hγ0]
    exact (quarticTransition_analytic p hp).differentiableAt.hasFDerivAt
  have hc := hA.comp_hasDerivAt 0 hγ
  have hd := (hu.inv (by simpa using hp)).prodMk
    (hz.div (hu.pow 2) (by simpa using pow_ne_zero 2 hp))
  have he := hc.unique hd
  calc
    _ = _ := he
    _ = _ := by
      apply Prod.ext <;>
        simp only [Pi.pow_apply,zero_mul,add_zero,show 2-1 = (1:ℕ) by decide,pow_one,Nat.cast_ofNat] <;>
        field_simp [hp] <;> ring

lemma quarticTransition_velocity_true (x : ℝ) (p : Preprint.SquarePatch x) (hp : p.val.1 ≠ 0) :
    fderiv ℂ quarticTransition p.val (Preprint.squareVelocity x true p.val) =
      Preprint.squareVelocity x false (quarticTransition p.val) := by
  rw [quarticTransition_fderiv _ _ hp]
  apply Prod.ext
  · dsimp [Preprint.squareVelocity,quarticTransition]
    field_simp [hp] <;> ring
  · dsimp [Preprint.squareVelocity,quarticTransition]
    have he := p.property
    change p.val.2^2 = Preprint.squareQuartic x p.val.1 at he
    unfold Preprint.squareQuartic at he
    linear_combination (norm := (field_simp [hp] <;> ring)) (-1/p.val.1^3)*he

lemma quarticTransition_velocity (x : ℝ) (side : Bool) (p : Preprint.SquarePatch x)
    (hp : p.val.1 ≠ 0) :
    fderiv ℂ quarticTransition p.val (Preprint.squareVelocity x side p.val) =
      Preprint.squareVelocity x (!side) (quarticTransition p.val) := by
  cases side with
  | true => exact quarticTransition_velocity_true x p hp
  | false =>
    rw [squareVelocity_false,map_neg,quarticTransition_velocity_true x p hp,squareVelocity_false,neg_neg]
    rfl

end HarperSquare.ProveWalk
