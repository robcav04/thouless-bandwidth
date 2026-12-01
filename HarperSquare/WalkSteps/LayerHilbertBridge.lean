import HarperSquare.WalkSteps.LayerHilbertWalk

/-! §3.1: the Hilbert operators have exactly the coordinate action
of the formal layer formula. This inclusion respects operator composition,
so the existing generalized Fourier waves compute the same walk's symbol. -/
noncomputable section
namespace HarperSquare.WalkSteps

def stackedCoordinates {f : Flux} (ψ : StackedState f) : ℤ → EndVector f :=
  fun n i => ψ n i

def StackedRealizes {f : Flux} (A : StackedOperator f)
    (B : Module.End ℂ (ℤ → EndVector f)) : Prop :=
  ∀ ψ n i, A ψ n i=B (stackedCoordinates ψ) n i

lemma stacked_realizes_add {f : Flux} {A C : StackedOperator f}
    {B D : Module.End ℂ (ℤ → EndVector f)}
    (hA : StackedRealizes A B) (hC : StackedRealizes C D) :
    StackedRealizes (A+C) (B+D) := by
  intro ψ n i
  change A ψ n i+C ψ n i=B (stackedCoordinates ψ) n i+D (stackedCoordinates ψ) n i
  rw [hA,hC]

lemma stacked_realizes_mul {f : Flux} {A C : StackedOperator f}
    {B D : Module.End ℂ (ℤ → EndVector f)}
    (hA : StackedRealizes A B) (hC : StackedRealizes C D) :
    StackedRealizes (A*C) (B*D) := by
  intro ψ n i
  change A (C ψ) n i=B (D (stackedCoordinates ψ)) n i
  rw [hA]
  apply congrArg (fun v : ℤ → EndVector f => B v n i)
  funext m j
  exact hC ψ m j

end HarperSquare.WalkSteps
