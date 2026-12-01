import HarperSquare.ExampleProofs.Pauli
import HarperSquare.Reduction

noncomputable section
open scoped ComplexConjugate
open Matrix Polynomial
namespace HarperSquare.ExampleProofs
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

def twoSiteFlux : Flux := ⟨1,2,by decide,by decide,by decide⟩

end HarperSquare.ExampleProofs
