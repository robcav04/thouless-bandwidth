import HarperSquare.ProveSite.HilbertBridge
import HarperSquare.ProveSite.HilbertSpectrum
import HarperSquare.Core
import HarperSquare.ProveSite.Hops

set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology InnerProductSpace
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare.Preprint

abbrev SquareState := lp (fun _ : ℤ × ℤ => ℂ) 2
abbrev SquareOperator := SquareState →L[ℂ] SquareState

/-- §§1–2: the specified coordinate formulas define unitary bounded hops on
ℓ²(ℤ²). This existence statement makes the Hilbert-space objects available
without confusing them with endomorphisms of all formal amplitudes. -/
theorem square_hops_exist (f : Flux) :
    ∃ hops : SquareOperator × SquareOperator,
      (∀ ψ : SquareState, ∀ n m : ℤ,
        hops.1 ψ (n,m) = ψ (n+1,m) ∧
        hops.2 ψ (n,m) = omega f^n*ψ (n,m+1)) ∧
      hops.1.adjoint*hops.1 = 1 ∧ hops.1*hops.1.adjoint = 1 ∧
      hops.2.adjoint*hops.2 = 1 ∧ hops.2*hops.2.adjoint = 1 := by
  -- §§1–2: reindexing the lattice preserves the square sum, as does
  -- multiplication by the magnetic phase. The inverse translations are
  -- consequently the Hilbert adjoints.
  refine ⟨((ProveSite.eastIsometry : SquareOperator),
    (ProveSite.northIsometry f : SquareOperator)), ?_, ?_⟩
  · intro ψ n m
    exact ⟨ProveSite.eastIsometry_apply ψ n m, ProveSite.northIsometry_apply f ψ n m⟩
  · exact ⟨(ProveSite.isometry_unitary _).1, (ProveSite.isometry_unitary _).2,
      (ProveSite.isometry_unitary _).1, (ProveSite.isometry_unitary _).2⟩

def hilbertU (f : Flux) : SquareOperator := (Classical.choose (square_hops_exist f)).1
def hilbertV (f : Flux) : SquareOperator := (Classical.choose (square_hops_exist f)).2
def hilbertH (f : Flux) : SquareOperator :=
  hilbertU f+(hilbertU f).adjoint+hilbertV f+(hilbertV f).adjoint
def originVector : SquareState := lp.single 2 (0,0) 1
def hilbertSpectrum (f : Flux) : Set ℝ := {E | (E:ℂ) ∈ spectrum ℂ (hilbertH f)}

/-- §§1–2: the coordinate realization, unitarity, commutation, and the
relation to the all-amplitudes operator. -/
theorem hilbert_hops_spec (f : Flux) :
    (∀ ψ : SquareState, ∀ n m : ℤ,
      hilbertU f ψ (n,m) = ψ (n+1,m) ∧
      hilbertV f ψ (n,m) = omega f^n*ψ (n,m+1) ∧
      hilbertH f ψ (n,m) = squareHarper f (fun s => ψ s) (n,m)) ∧
    hilbertU f*hilbertV f = omega f • (hilbertV f*hilbertU f) ∧
    (hilbertU f).adjoint*hilbertU f = 1 ∧ hilbertU f*(hilbertU f).adjoint = 1 ∧
    (hilbertV f).adjoint*hilbertV f = 1 ∧ hilbertV f*(hilbertV f).adjoint = 1 := by
  -- §§1–2: use the specified coordinate translations, then apply their
  -- inverse formulas to the adjoints. The commutation is the single
  -- magnetic phase acquired by translating the north hop east once.
  have h := Classical.choose_spec (square_hops_exist f)
  change (∀ ψ : SquareState, ∀ n m : ℤ,
      hilbertU f ψ (n,m) = ψ (n+1,m) ∧
      hilbertV f ψ (n,m) = omega f^n*ψ (n,m+1)) ∧
    (hilbertU f).adjoint*hilbertU f = 1 ∧ hilbertU f*(hilbertU f).adjoint = 1 ∧
    (hilbertV f).adjoint*hilbertV f = 1 ∧ hilbertV f*(hilbertV f).adjoint = 1 at h
  have hω : omega f ≠ 0 := by
    intro hz
    simpa [hz] using ProveSite.omega_norm_one f
  have hu (ψ : SquareState) (n m : ℤ) :
      (hilbertU f).adjoint ψ (n,m) = ψ (n-1,m) := by
    have hh := congrArg (fun A : SquareOperator => A ψ (n-1,m)) h.2.2.1
    change hilbertU f ((hilbertU f).adjoint ψ) (n-1,m) = ψ (n-1,m) at hh
    simpa only [(h.1 _ _ _).1, sub_add_cancel] using hh
  have hv (ψ : SquareState) (n m : ℤ) :
      (hilbertV f).adjoint ψ (n,m) = omega f^(-n)*ψ (n,m-1) := by
    have hh := congrArg (fun A : SquareOperator => A ψ (n,m-1)) h.2.2.2.2
    change hilbertV f ((hilbertV f).adjoint ψ) (n,m-1) = ψ (n,m-1) at hh
    rw [(h.1 _ _ _).2] at hh
    simp only [sub_add_cancel] at hh
    apply mul_left_cancel₀ (zpow_ne_zero n hω)
    rw [hh, ← mul_assoc, ← zpow_add₀ hω]
    simp
  refine ⟨?_, ?_, h.2⟩
  · intro ψ n m
    refine ⟨(h.1 ψ n m).1, (h.1 ψ n m).2, ?_⟩
    change hilbertU f ψ (n,m) + (hilbertU f).adjoint ψ (n,m) +
      hilbertV f ψ (n,m) + (hilbertV f).adjoint ψ (n,m) = _
    rw [(h.1 _ _ _).1, (h.1 _ _ _).2, hu, hv]
    change ψ (n+1,m) + ψ (n-1,m) + omega f^n*ψ (n,m+1) +
      omega f^(-n)*ψ (n,m-1) =
      ψ (n+1,m) + omega f^n*ψ (n,m+1) + ψ (n-1,m) + omega f^(-n)*ψ (n,m-1)
    ring
  · apply ContinuousLinearMap.ext
    intro ψ
    apply lp.ext
    funext ⟨n,m⟩
    change hilbertU f (hilbertV f ψ) (n,m) =
      omega f * hilbertV f (hilbertU f ψ) (n,m)
    rw [(h.1 _ _ _).1, (h.1 _ _ _).2, (h.1 _ _ _).2, (h.1 _ _ _).1,
      zpow_add₀ hω]
    simp [mul_assoc, mul_left_comm]

/-- Proposition 2.1, Cayley--Hamilton part: restrict the whole-period
formal-amplitude identity through the coordinate inclusion into ℓ². -/
theorem hilbert_chambers_identity (f : Flux) :
    Polynomial.aeval (hilbertH f) (P f) =
      hilbertU f^f.q+((hilbertU f).adjoint)^f.q+
        hilbertV f^f.q+((hilbertV f).adjoint)^f.q := by
  have h := hilbert_hops_spec f
  have hω : omega f ≠ 0 := by
    intro hz
    simpa [hz] using ProveSite.omega_norm_one f
  have hu (ψ : SquareState) (n m : ℤ) :
      (hilbertU f).adjoint ψ (n,m) = ψ (n-1,m) := by
    have hh := congrArg (fun A : SquareOperator => A ψ (n-1,m)) h.2.2.2.1
    change hilbertU f ((hilbertU f).adjoint ψ) (n-1,m) = ψ (n-1,m) at hh
    simpa only [(h.1 _ _ _).1,sub_add_cancel] using hh
  have hv (ψ : SquareState) (n m : ℤ) :
      (hilbertV f).adjoint ψ (n,m) = omega f^(-n)*ψ (n,m-1) := by
    have hh := congrArg (fun A : SquareOperator => A ψ (n,m-1)) h.2.2.2.2.2
    change hilbertV f ((hilbertV f).adjoint ψ) (n,m-1) = ψ (n,m-1) at hh
    rw [(h.1 _ _ _).2.1] at hh
    simp only [sub_add_cancel] at hh
    apply mul_left_cancel₀ (zpow_ne_zero n hω)
    rw [hh,← mul_assoc,← zpow_add₀ hω]
    simp
  apply ProveSite.bounded_chambers f (hilbertH f) (hilbertU f) (hilbertV f)
  · intro ψ ⟨n,m⟩
    exact (h.1 ψ n m).2.2
  · intro ψ ⟨n,m⟩
    exact (h.1 ψ n m).1
  · intro ψ ⟨n,m⟩
    exact hu ψ n m
  · intro ψ ⟨n,m⟩
    exact (h.1 ψ n m).2.1
  · intro ψ ⟨n,m⟩
    exact hv ψ n m
/-- Proposition 2.1 on the Hilbert space actually named in the preprint. -/
theorem hilbert_chambers (f : Flux) :
    Polynomial.aeval (hilbertH f) (P f) =
      hilbertU f^f.q+((hilbertU f).adjoint)^f.q+
        hilbertV f^f.q+((hilbertV f).adjoint)^f.q ∧
    hilbertSpectrum f = fullSpectrum f := by
  -- Proposition 2.1, §2.1: reassemble the magnetic-cell blocks by the
  -- unitary Bloch transform, then take their spectral union over both wraps.
  refine ⟨hilbert_chambers_identity f, ?_⟩
  have hu : hilbertU f=(ProveSite.eastIsometry : SquareOperator) := by
    apply ContinuousLinearMap.ext
    intro ψ
    apply lp.ext
    funext ⟨n,m⟩
    exact ((hilbert_hops_spec f).1 ψ n m).1.trans
      (ProveSite.eastIsometry_apply ψ n m).symm
  have hv : hilbertV f=(ProveSite.northIsometry f : SquareOperator) := by
    apply ContinuousLinearMap.ext
    intro ψ
    apply lp.ext
    funext ⟨n,m⟩
    exact ((hilbert_hops_spec f).1 ψ n m).2.1.trans
      (ProveSite.northIsometry_apply f ψ n m).symm
  have hH : hilbertH f=ProveSite.latticeHamiltonian f := by
    simp only [hilbertH,ProveSite.latticeHamiltonian,hu,hv] <;> rfl
  change {E : ℝ | (E : ℂ) ∈ spectrum ℂ (hilbertH f)}=fullSpectrum f
  rw [hH]
  exact ProveSite.lattice_bloch_spectrum f

end HarperSquare.Preprint

