import HarperSquare.ProveSite.BlochIndex
import HarperSquare.ProveSite.BlochSpectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import HarperSquare.EnergyAlgebra

/-! Proposition 2.1: the Fourier transform sends the lattice translations
to the finite magnetic-cell translations with their Bloch closing phases. -/
noncomputable section
set_option synthInstance.maxHeartbeats 100000
open scoped ENNReal InnerProductSpace ComplexConjugate
open MeasureTheory Matrix
namespace HarperSquare.ProveSite

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

def cellPred (f : Flux) (j : Fin f.q) : Fin f.q :=
  ⟨if j.val=0 then f.q-1 else j.val-1,by split_ifs <;> have := f.q_pos <;> omega⟩

def eastFrequency (j : ℕ) (n : Fin 2 → ℤ) : Fin 2 → ℤ :=
  n + if j=0 then Pi.single 0 (-1) else 0

def northFrequency (n : Fin 2 → ℤ) : Fin 2 → ℤ := n+Pi.single 1 (-1)

def blochU (f : Flux) : C(BlochTorus,Cell f.q →L[ℂ] Cell f.q) :=
  ⟨fun x => Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) (Matrix.of fun a b : Fin f.q =>
    if a=cellPred f b then if b.val=0 then fourier (-1) (x 0) else 1 else 0),by
    apply (Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.comp
    exact continuous_pi fun a => continuous_pi fun b => by
      simp only [Matrix.of_apply]; split_ifs <;> fun_prop⟩

def blochV (f : Flux) : C(BlochTorus,Cell f.q →L[ℂ] Cell f.q) :=
  ⟨fun x => Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ) (Matrix.diagonal (fun j : Fin f.q =>
      omega f^(j.val : ℤ)*fourier (-1) (x 1))),by
    apply (Matrix.toEuclideanCLM (n := Fin f.q) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.comp
    exact continuous_pi fun a => continuous_pi fun b => by
      simp only [Matrix.diagonal_apply]; split_ifs <;> fun_prop⟩

theorem lp_operator_ext {f : Flux} (A B : LatticeState →L[ℂ] BlochState f.q)
    (h : ∀ s, A (lp.single 2 s 1)=B (lp.single 2 s 1)) : A=B := by
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞)≠⊤)
  intro s
  apply ContinuousLinearMap.ext
  intro c
  change A (lp.single 2 s c)=B (lp.single 2 s c)
  have hs : (lp.single 2 s c : LatticeState)=c • lp.single 2 s 1 := by
    simpa using (lp.single_smul (E := fun _ : Lattice => ℂ) 2 s c 1)
  simp only [hs,map_smul,h s]

theorem permutation_single (e : Lattice ≃ Lattice) (w : Lattice → ℂ) (hw : ∀s, ‖w s‖=1)
    (s : Lattice) :
    weightedPermutationEquiv e w hw (lp.single 2 s 1)=
      w (e.symm s) • lp.single 2 (e.symm s) 1 := by
  ext t
  rw [weightedPermutationEquiv_apply]
  by_cases ht : t=e.symm s
  · subst t; simp
  · have he : e t ≠ s := fun h => ht ((e.apply_eq_iff_eq_symm_apply).mp h)
    simp [lp.single_apply,Pi.single_apply,he,ht]

theorem east_single (s : Lattice) :
    eastIsometry (lp.single 2 s 1)=lp.single 2 (s.1-1,s.2) 1 := by
  simpa [eastIsometry,latticeShift] using permutation_single (latticeShift 1 0)
    (fun _ => 1) (by simp) s

theorem north_single (f : Flux) (s : Lattice) :
    northIsometry f (lp.single 2 s 1)=omega f^s.1 • lp.single 2 (s.1,s.2-1) 1 := by
  simpa [northIsometry,latticeShift] using permutation_single (latticeShift 0 1)
    (fun i => omega f^i.1) (by intro i; simp [norm_zpow,omega_norm_one]) s

theorem cellIndex_east (f : Flux) (j : Fin f.q) (n : Fin 2 → ℤ) :
    cellIndex f (((cellIndex f).symm (j,n)).1 - 1, n 1)=
      (cellPred f j,eastFrequency j.val n) := by
  apply (cellIndex f).symm.injective
  rw [Equiv.symm_apply_apply]
  simp only [cellIndex_symm]
  simp only [eastFrequency,cellPred,Pi.add_apply]
  by_cases hj : j.val=0
  · simp only [hj,ite_true,Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (1:Fin 2)≠0),add_zero]
    simp only [Nat.cast_sub (by have := f.q_pos; omega : 1≤f.q),Nat.cast_one]
    ext <;> dsimp <;> push_cast <;> ring
  · simp only [hj,ite_false,Pi.zero_apply,add_zero]
    simp only [Nat.cast_sub (by omega : 1≤j.val),Nat.cast_one]
    ext <;> dsimp <;> ring

theorem cellIndex_north (f : Flux) (j : Fin f.q) (n : Fin 2 → ℤ) :
    cellIndex f (((cellIndex f).symm (j,n)).1,n 1-1)=(j,northFrequency n) := by
  apply (cellIndex f).symm.injective
  rw [Equiv.symm_apply_apply]
  simp only [cellIndex_symm]
  simp [northFrequency,Pi.add_apply,Pi.single_apply,sub_eq_add_neg]

theorem fourier_eastFrequency (j : ℕ) (n : Fin 2 → ℤ) (x : BlochTorus) :
    UnitAddTorus.mFourier (eastFrequency j n) x=
      (if j=0 then fourier (-1) (x 0) else 1)*UnitAddTorus.mFourier n x := by
  simp only [eastFrequency]
  split_ifs
  · rw [UnitAddTorus.mFourier_add]
    have hs : UnitAddTorus.mFourier (Pi.single (0:Fin 2) (-1)) x=fourier (-1) (x 0) := by
      simp [UnitAddTorus.mFourier,Fin.prod_univ_two]
    rw [hs,mul_comm]
  · simp only [add_zero,one_mul]

theorem fourier_northFrequency (n : Fin 2 → ℤ) (x : BlochTorus) :
    UnitAddTorus.mFourier (northFrequency n) x=
      fourier (-1) (x 1)*UnitAddTorus.mFourier n x := by
  rw [northFrequency,UnitAddTorus.mFourier_add]
  have hs : UnitAddTorus.mFourier (Pi.single (1:Fin 2) (-1)) x=fourier (-1) (x 1) := by
    simp [UnitAddTorus.mFourier,Fin.prod_univ_two]
  rw [hs,mul_comm]

theorem blochU_wave (f : Flux) (j : Fin f.q) (n : Fin 2 → ℤ) :
    (⟨fun x => blochU f x (cellWave f.q (j,n) x),by fun_prop⟩ : C(BlochTorus,Cell f.q))=
      cellWave f.q (cellPred f j,eastFrequency j.val n) := by
  ext x a
  simp only [ContinuousMap.coe_mk,cellWave,map_smul,EuclideanSpace.basisFun_apply,
    PiLp.smul_apply,smul_eq_mul]
  change UnitAddTorus.mFourier n x *
    ((Matrix.of fun a b : Fin f.q => if a=cellPred f b then if b.val=0 then fourier (-1) (x 0)
      else 1 else 0) *ᵥ Pi.single j 1) a = _
  rw [Matrix.mulVec_single_one,fourier_eastFrequency]
  simp only [PiLp.single_apply,Matrix.col_apply]
  split_ifs <;> simp_all [mul_assoc,mul_comm,mul_left_comm]

theorem blochV_wave (f : Flux) (j : Fin f.q) (n : Fin 2 → ℤ) :
    (⟨fun x => blochV f x (cellWave f.q (j,n) x),by fun_prop⟩ : C(BlochTorus,Cell f.q))=
      omega f^(j.val:ℤ) • cellWave f.q (j,northFrequency n) := by
  ext x a
  simp only [ContinuousMap.coe_mk,cellWave,map_smul,EuclideanSpace.basisFun_apply,
    PiLp.smul_apply,smul_eq_mul,ContinuousMap.smul_apply]
  change UnitAddTorus.mFourier n x *
    ((Matrix.diagonal fun j : Fin f.q => omega f^(j.val:ℤ)*fourier (-1) (x 1)) *ᵥ Pi.single j 1) a = _
  rw [Matrix.mulVec_diagonal,fourier_northFrequency]
  simp only [PiLp.single_apply,Pi.single_apply,Pi.mul_apply]
  split_ifs <;> simp_all [mul_assoc,mul_comm,mul_left_comm]

theorem omega_cell (f : Flux) (k : ℤ) (j : Fin f.q) :
    omega f^(k*f.q+j.val)=omega f^(j.val:ℤ) := by
  rw [zpow_add₀ (omega_ne_zero f),mul_comm k (f.q:ℤ),_root_.zpow_mul,zpow_natCast,
    (omega_primitive f).pow_eq_one,_root_.one_zpow,one_mul]

theorem bloch_east_intertwines (f : Flux) :
    (blochTransform f : LatticeState →L[ℂ] BlochState f.q).comp
        (eastIsometry : LatticeState →L[ℂ] LatticeState)=
      (multiplicationL2 blochMeasure (blochU f)).comp
        (blochTransform f : LatticeState →L[ℂ] BlochState f.q) := by
  apply lp_operator_ext
  intro s
  obtain ⟨⟨j,n⟩,rfl⟩ := (cellIndex f).symm.surjective s
  change blochTransform f (eastIsometry (lp.single 2 ((cellIndex f).symm (j,n)) 1))=_
  rw [east_single,blochTransform_single]
  change cellWaveL2 f.q (cellIndex f (((cellIndex f).symm (j,n)).1-1,n 1))=
    multiplicationL2 blochMeasure (blochU f)
      (blochTransform f (lp.single 2 ((cellIndex f).symm (j,n)) 1))
  rw [cellIndex_east,blochTransform_single,Equiv.apply_symm_apply]
  change _=multiplicationL2 blochMeasure (blochU f)
    (ContinuousMap.toLp 2 blochMeasure ℂ (cellWave f.q (j,n)))
  rw [multiplicationL2_toLp,blochU_wave]
  rfl

theorem bloch_north_intertwines (f : Flux) :
    (blochTransform f : LatticeState →L[ℂ] BlochState f.q).comp
        (northIsometry f : LatticeState →L[ℂ] LatticeState)=
      (multiplicationL2 blochMeasure (blochV f)).comp
        (blochTransform f : LatticeState →L[ℂ] BlochState f.q) := by
  apply lp_operator_ext
  intro s
  obtain ⟨⟨j,n⟩,rfl⟩ := (cellIndex f).symm.surjective s
  change blochTransform f (northIsometry f (lp.single 2 ((cellIndex f).symm (j,n)) 1))=_
  rw [north_single,map_smul,blochTransform_single]
  change omega f^(n 0*f.q+j.val) •
    cellWaveL2 f.q (cellIndex f (((cellIndex f).symm (j,n)).1,n 1-1))=
    multiplicationL2 blochMeasure (blochV f)
      (blochTransform f (lp.single 2 ((cellIndex f).symm (j,n)) 1))
  rw [omega_cell,cellIndex_north,blochTransform_single,Equiv.apply_symm_apply]
  change _=multiplicationL2 blochMeasure (blochV f)
    (ContinuousMap.toLp 2 blochMeasure ℂ (cellWave f.q (j,n)))
  rw [multiplicationL2_toLp,blochV_wave,map_smul]
  rfl

theorem conjugate_intertwining {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : H ≃ₗᵢ[ℂ] K) (A : H →L[ℂ] H) (B : K →L[ℂ] K)
    (h : (e : H →L[ℂ] K).comp A=B.comp (e : H →L[ℂ] K)) : e.conjStarAlgEquiv A=B := by
  ext v
  have hv := congrArg (fun C : H →L[ℂ] K => C (e.symm v)) h
  change e (A (e.symm v))=B (e (e.symm v)) at hv
  change e (A (e.symm v))=B v
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hv

def blochH (f : Flux) : C(BlochTorus,Cell f.q →L[ℂ] Cell f.q) :=
  blochU f+star (blochU f)+blochV f+star (blochV f)

theorem blochH_selfAdjoint (f : Flux) : IsSelfAdjoint (blochH f) := by
  change star (blochH f)=blochH f
  simp only [blochH,star_add,star_star]
  abel

end HarperSquare.ProveSite
