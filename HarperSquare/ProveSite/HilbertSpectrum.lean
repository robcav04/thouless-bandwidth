import HarperSquare.ProveSite.BlochBlocks

/-! Proposition 2.1, last paragraph of its proof: reassemble the magnetic
blocks by the unitary Bloch transform, then take the union of block spectra.
The finite Chambers determinant and its relation to fullSpectrum were
already established in EnergyBloch. -/
noncomputable section
open scoped ENNReal InnerProductSpace
open MeasureTheory
namespace HarperSquare.ProveSite

def latticeHamiltonian (f : Flux) : LatticeState →L[ℂ] LatticeState :=
  (eastIsometry : LatticeState →L[ℂ] LatticeState)+star (eastIsometry : LatticeState →L[ℂ] LatticeState)+
    (northIsometry f : LatticeState →L[ℂ] LatticeState)+star (northIsometry f : LatticeState →L[ℂ] LatticeState)

theorem bloch_hamiltonian (f : Flux) :
    (blochTransform f).conjStarAlgEquiv (latticeHamiltonian f)=
      multiplicationRep blochMeasure (blochH f) := by
  have hu := conjugate_intertwining (blochTransform f) (eastIsometry : LatticeState →L[ℂ] LatticeState)
    (multiplicationL2 blochMeasure (blochU f)) (bloch_east_intertwines f)
  have hv := conjugate_intertwining (blochTransform f) (northIsometry f : LatticeState →L[ℂ] LatticeState)
    (multiplicationL2 blochMeasure (blochV f)) (bloch_north_intertwines f)
  simp only [latticeHamiltonian,blochH,map_add,map_star,hu,hv] <;> rfl

theorem lattice_bloch_spectrum (f : Flux) :
    {E : ℝ | (E : ℂ) ∈ spectrum ℂ (latticeHamiltonian f)}=fullSpectrum f := by
  ext E
  change (E : ℂ) ∈ spectrum ℂ (latticeHamiltonian f) ↔ E ∈ fullSpectrum f
  rw [← AlgEquiv.spectrum_eq (blochTransform f).conjStarAlgEquiv (latticeHamiltonian f),
    bloch_hamiltonian,continuous_family_spectrum blochMeasure (blochH f) (blochH_selfAdjoint f) E,
    energy_bloch_union]
  change (∃ x, (E : ℂ) ∈ spectrum ℂ (blochH f x)) ↔
    ∃ a b : ℝ, (Hblock f a b).charpoly.eval (E : ℂ)=0
  constructor
  · rintro ⟨x,hx⟩
    have hr : blochH f x ∈ Set.range (fun ab : ℝ×ℝ =>
        Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) (Hblock f ab.1 ab.2)) := by
      rw [← blochH_all_blocks f]
      exact Set.mem_range_self x
    obtain ⟨⟨a,b⟩,hab⟩ := hr
    rw [← hab,matrix_operator_spectrum] at hx
    exact ⟨a,b,hx⟩
  · rintro ⟨a,b,hab⟩
    have hr : Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) (Hblock f a b) ∈
        Set.range (fun x => blochH f x) := by
      rw [blochH_all_blocks f]
      exact Set.mem_range_self (a,b)
    obtain ⟨x,hx⟩ := hr
    change blochH f x=Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) (Hblock f a b) at hx
    refine ⟨x,?_⟩
    rw [hx,matrix_operator_spectrum]
    exact hab

end HarperSquare.ProveSite
