import HarperSquare.WalkSteps.LayerHilbertBasics
import HarperSquare.WalkSteps.Polarisation

/-! §3.1: the walk is a product of three unitary operations on the
stack. Orthogonal polarizations move independently, with inverse layer
translations, followed in operator order by the on-site channel exchange. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace HarperSquare.WalkSteps

def plusMatrix {f : Flux} (S : CellMatrix f) : CellMatrix f := (1/2:ℂ) • (1+S)
def minusMatrix {f : Flux} (S : CellMatrix f) : CellMatrix f := (1/2:ℂ) • (1-S)

lemma selective_unitary (f : Flux) (P Q Z Zi : StackedOperator f)
    (hP : P.adjoint=P) (hQ : Q.adjoint=Q) (hZ : Z.adjoint=Zi)
    (hPP : P*P=P) (hQQ : Q*Q=Q) (hPQ : P*Q=0) (hQP : Q*P=0)
    (hsum : P+Q=1) (hZiZ : Zi*Z=1) (hZZi : Z*Zi=1)
    (hPZ : P*Z=Z*P) (hPZi : P*Zi=Zi*P) (hQZ : Q*Z=Z*Q) :
    (P+Z*Q).adjoint*(P+Z*Q)=1 ∧ (P+Z*Q)*(P+Z*Q).adjoint=1 := by
  have hs : (P+Z*Q).adjoint=P+Q*Zi := by
    calc
      _ = P.adjoint+(Z*Q).adjoint := star_add P (Z*Q)
      _ = P.adjoint+Q.adjoint*Z.adjoint :=
        congrArg (fun T : StackedOperator f => P.adjoint+T) (star_mul Z Q)
      _ = _ := by rw [hP,hQ,hZ]
  have h1 : P*(Z*Q)=0 := by
    rw [← mul_assoc,hPZ,mul_assoc,hPQ,mul_zero]
  have h2 : (Q*Zi)*P=0 := by
    rw [mul_assoc,← hPZi,← mul_assoc,hQP,zero_mul]
  have h3 : (Q*Zi)*(Z*Q)=Q := by
    calc
      _ = Q*(Zi*Z)*Q := by simp only [mul_assoc]
      _ = Q := by rw [hZiZ,mul_one,hQQ]
  have h4 : P*(Q*Zi)=0 := by rw [← mul_assoc,hPQ,zero_mul]
  have h5 : (Z*Q)*P=0 := by rw [mul_assoc,hQP,mul_zero]
  have h6 : (Z*Q)*(Q*Zi)=Q := by
    calc
      _ = Z*(Q*Q)*Zi := by simp only [mul_assoc]
      _ = (Z*Q)*Zi := by rw [hQQ]
      _ = (Q*Z)*Zi := by rw [hQZ]
      _ = Q := by rw [mul_assoc,hZZi,mul_one]
  rw [hs]
  constructor
  · simp only [add_mul,mul_add,hPP,h1,h2,h3,add_zero,zero_add,hsum]
  · simp only [add_mul,mul_add,hPP,h4,h5,h6,add_zero,zero_add,hsum]

def polarizedLayerStep (f : Flux) (S : CellMatrix f) (d : ℤ) : StackedOperator f :=
  fiberMatrix f (plusMatrix S)+layerShift f d*fiberMatrix f (minusMatrix S)

lemma polarizedLayerStep_unitary (f : Flux) (S : CellMatrix f)
    (hS : S.conjTranspose=S) (hSS : S*S=1) (d : ℤ) :
    (polarizedLayerStep f S d).adjoint*polarizedLayerStep f S d=1 ∧
      polarizedLayerStep f S d*(polarizedLayerStep f S d).adjoint=1 := by
  obtain ⟨hp,hq,hpp,hqq,hpq,hqp,hsum,-,-⟩ := polarisation_algebra S hS hSS
  apply selective_unitary f
  · rw [fiberMatrix_adjoint]; exact congrArg (fiberMatrix f) hp
  · rw [fiberMatrix_adjoint]; exact congrArg (fiberMatrix f) hq
  · exact layerShift_adjoint f d
  · rw [← fiberMatrix_mul]; exact congrArg (fiberMatrix f) hpp
  · rw [← fiberMatrix_mul]; exact congrArg (fiberMatrix f) hqq
  · rw [← fiberMatrix_mul]
    dsimp only [plusMatrix,minusMatrix]
    rw [hpq,fiberMatrix_zero]
  · rw [← fiberMatrix_mul]
    dsimp only [plusMatrix,minusMatrix]
    rw [hqp,fiberMatrix_zero]
  · rw [← fiberMatrix_add]
    dsimp only [plusMatrix,minusMatrix]
    rw [hsum,fiberMatrix_one]
  · rw [layerShift_mul,neg_add_cancel,layerShift_zero]
  · rw [layerShift_mul,add_neg_cancel,layerShift_zero]
  · exact (layerShift_fiberMatrix f d _).symm
  · exact (layerShift_fiberMatrix f (-d) _).symm
  · exact (layerShift_fiberMatrix f d _).symm

def hilbertEastStep (f : Flux) (a : ℝ) : StackedOperator f :=
  polarizedLayerStep f (swap f (blockU f a)) (-1)

def hilbertNorthStep (f : Flux) (b : ℝ) : StackedOperator f :=
  polarizedLayerStep f (-swap f (blockV f b)) 1

def hilbertSiteExchange (f : Flux) : StackedOperator f :=
  fiberMatrix f ((-Complex.I) • swap f 1)

def hilbertLayerTick (f : Flux) (a b : ℝ) : StackedOperator f :=
  hilbertEastStep f a*hilbertNorthStep f b*hilbertSiteExchange f

lemma hilbertEastStep_unitary (f : Flux) (a : ℝ) :
    (hilbertEastStep f a).adjoint*hilbertEastStep f a=1 ∧
      hilbertEastStep f a*(hilbertEastStep f a).adjoint=1 := by
  exact polarizedLayerStep_unitary f _ (StopProofs.swap_hermitian f _)
    (StopProofs.swap_square f _ (mul_eq_one_comm.mp (StopProofs.blockU_unitary f a))
      (StopProofs.blockU_unitary f a)) (-1)

lemma hilbertNorthStep_unitary (f : Flux) (b : ℝ) :
    (hilbertNorthStep f b).adjoint*hilbertNorthStep f b=1 ∧
      hilbertNorthStep f b*(hilbertNorthStep f b).adjoint=1 := by
  apply polarizedLayerStep_unitary f
  · simp [StopProofs.swap_hermitian]
  · simpa only [neg_mul_neg] using StopProofs.swap_square f _
      (mul_eq_one_comm.mp (StopProofs.blockV_unitary f b)) (StopProofs.blockV_unitary f b)

lemma hilbertSiteExchange_unitary (f : Flux) :
    (hilbertSiteExchange f).adjoint*hilbertSiteExchange f=1 ∧
      hilbertSiteExchange f*(hilbertSiteExchange f).adjoint=1 := by
  have hs : (((-Complex.I) • swap f 1).conjTranspose)*((-Complex.I) • swap f 1)=1 := by
    simp [Matrix.conjTranspose_smul,StopProofs.swap_hermitian,smul_mul_assoc,mul_smul_comm,
      smul_smul,StopProofs.swap_one_square,Complex.star_def]
  constructor
  · rw [hilbertSiteExchange,fiberMatrix_adjoint,← fiberMatrix_mul,hs,fiberMatrix_one]
  · rw [hilbertSiteExchange,fiberMatrix_adjoint,← fiberMatrix_mul,mul_eq_one_comm.mp hs,fiberMatrix_one]

lemma stacked_unitary_mul (f : Flux) (A B : StackedOperator f)
    (hA : A.adjoint*A=1 ∧ A*A.adjoint=1) (hB : B.adjoint*B=1 ∧ B*B.adjoint=1) :
    (A*B).adjoint*(A*B)=1 ∧ (A*B)*(A*B).adjoint=1 := by
  have hs : (A*B).adjoint=B.adjoint*A.adjoint := star_mul A B
  rw [hs]
  constructor
  · calc
      _ = B.adjoint*(A.adjoint*A)*B := by simp only [mul_assoc]
      _ = 1 := by rw [hA.1,mul_one,hB.1]
  · calc
      _ = A*(B*B.adjoint)*A.adjoint := by simp only [mul_assoc]
      _ = 1 := by rw [hB.2,mul_one,hA.2]

lemma hilbertLayerTick_unitary (f : Flux) (a b : ℝ) :
    (hilbertLayerTick f a b).adjoint*hilbertLayerTick f a b=1 ∧
      hilbertLayerTick f a b*(hilbertLayerTick f a b).adjoint=1 :=
  stacked_unitary_mul f _ _
    (stacked_unitary_mul f _ _ (hilbertEastStep_unitary f a) (hilbertNorthStep_unitary f b))
    (hilbertSiteExchange_unitary f)

def layeredWalkEquiv (f : Flux) (a b : ℝ) : StackedState f ≃ₗᵢ[ℂ] StackedState f :=
  unitaryStackedEquiv f (hilbertLayerTick f a b)
    (hilbertLayerTick_unitary f a b).1 (hilbertLayerTick_unitary f a b).2

end HarperSquare.WalkSteps
