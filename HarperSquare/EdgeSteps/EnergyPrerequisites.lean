import HarperSquare.EdgeSteps.RolleCurvature
import HarperSquare.EdgeSteps.ReferenceRepresentation
import HarperSquare.BlockSteps.CutIdentification
import HarperSquare.BlockSteps.TiedSimplicity
import HarperSquare.BlockSteps.CentralRolle
import HarperSquare.BlockSteps.DiagonalWave
import HarperSquare.EnergyHyperbolic
import HarperSquare.EnergyPath
import HarperSquare.EnergyEigen
import HarperSquare.EnergyCoarea
import HarperSquare.EnergyBloch
import HarperSquare.EnergyChambers
import HarperSquare.EnergyOperator
import HarperSquare.FoldProofs.Elementary
import HarperSquare.Core
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import HarperSquare.FoldProofs.LogBound
import HarperSquare.FoldProofs.ReferenceEdges
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import HarperSquare.FoldProofs.Central
import HarperSquare.FoldProofs.ReferenceSeries
import HarperSquare.FoldProofs.TangentIntegral
import HarperSquare.FoldProofs.InteriorHarmonics
import HarperSquare.FoldProofs.LogHarmonics
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import HarperSquare.FoldProofs.Coarea
import HarperSquare.FoldProofs.EdgeExterior
import HarperSquare.FoldProofs.DensityTail
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import HarperSquare.FoldProofs.ReciprocalFold
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import HarperSquare.FoldProofs.KernelHeight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import HarperSquare.FoldProofs.ReciprocalTest
import HarperSquare.FoldProofs.PolynomialL1
import Mathlib.MeasureTheory.Measure.OpenPos
import HarperSquare.FoldProofs.ReferenceFinite
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Algebra.Polynomial.Splits
import HarperSquare.FoldProofs.ReferenceContinuity

noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare

/-! Proposition 2.1, separated into its actual spectral and path obligations. -/
theorem prop1_magnetic_commutation (f : Flux) :
    east * north f = omega f • (north f * east) := by
  ext v s
  change omega f ^ (s.1+1) * v (s.1+1,s.2+1) =
    omega f * (omega f ^ s.1 * v (s.1+1,s.2+1))
  rw [zpow_add₀ (omega_ne_zero f)]
  simp [mul_comm, mul_assoc]

theorem prop1_chambers (f : Flux) (a b E : ℝ) :
    (Hblock f a b).charpoly.eval (E : ℂ) =
      ((Polynomial.eval E (P f) : ℝ) : ℂ) - phase a - (phase a)⁻¹ -
        phase ((f.q : ℝ)*b) - (phase ((f.q : ℝ)*b))⁻¹ := by
  exact energy_chambers f a b E

theorem prop1_operator_chambers (f : Flux) :
    Polynomial.aeval (squareHarper f) (P f) =
      east^f.q + west^f.q + (north f)^f.q + (south f)^f.q := by
  exact energy_operator_chambers f

theorem prop1_spectrum (f : Flux) :
    fullSpectrum f = {E | |(P f).eval E| ≤ 4} := by
  exact energy_spectrum_of_chambers f (prop1_chambers f)

theorem prop1_bloch_union (f : Flux) :
    fullSpectrum f = {E : ℝ | ∃ a b : ℝ, (Hblock f a b).charpoly.eval (E : ℂ) = 0} := by
  exact energy_bloch_union f

theorem prop1_polynomial (f : Flux) :
    (P f).Monic ∧ (P f).natDegree = f.q ∧
      (∀ E : ℝ, (P f).eval (-E) = (-1:ℝ)^f.q * (P f).eval E) := by
  refine ⟨(openPath f).charpoly_monic, ?_, ?_⟩
  · simp [P]
  · intro E
    rw [P, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal]
    have he : (-E) • (1 : Matrix (Fin f.q) (Fin f.q) ℝ) - openPath f =
        -(E • 1 - (-openPath f)) := by module
    rw [he, det_neg]
    rw [smul_one_eq_diagonal, ← scalar_apply, ← eval_charpoly, path_charpoly_neg]
    simp [P]

theorem level_polynomial_ne_zero (f : Flux) (x : ℝ) : P f - C (4*x) ≠ 0 := by
  intro h
  have hdeg := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
  rw [(prop1_polynomial f).2.1, natDegree_C] at hdeg
  exact (Nat.ne_of_gt f.q_pos) hdeg

theorem mem_levelRoots_iff (f : Flux) (x e : ℝ) :
    e ∈ levelRoots f x ↔ (P f).eval e = 4*x := by
  simp only [levelRoots, Multiset.mem_toFinset, Polynomial.mem_roots (level_polynomial_ne_zero f x),
    Polynomial.IsRoot, eval_sub, eval_C, sub_eq_zero]

theorem prop1_simple_roots (f : Flux) (x : ℝ) (hx : x ∈ band) :
    (levelRoots f x).card = f.q ∧
      ∀ e ∈ levelRoots f x, (P f).eval e = 4*x ∧ (P f).derivative.eval e ≠ 0 := by
  -- Proposition 2.1, final paragraph: tied Hermitian determinant,
  -- nonzero phase derivative, vanishing cofactors at a double root.
  exact BlockSteps.simple_levelRoots_of_chambers f (prop1_polynomial f).2.1
    (prop1_chambers f) x hx

theorem prop1_coarea (f : Flux) : energyMeasure f = densityMeasure (g f) := by
  exact energy_coarea_of_degree f (prop1_polynomial f).2.1

theorem prop1_chord_product (f : Flux) :
    (∏ j ∈ Finset.range (f.q-1), chord f (j+1)) = f.q := by
  have hq : f.q-1+1 = f.q := Nat.sub_add_cancel f.q_pos
  have hh := IsPrimitiveRoot.prod_one_sub_pow_eq_order
    (n := f.q-1) (μ := omega f) (by simpa [hq] using omega_primitive f)
  simpa [chord, norm_prod, ← Nat.cast_add_one, hq] using congrArg norm hh

theorem prop1_chord_reflection (f : Flux) (j : ℕ) (hj : 0 < j) (hjq : j < f.q) :
    chord f j = chord f (f.q-j) := by
  have hp := (omega_primitive f).pow_eq_one
  have hn := (omega_primitive f).norm'_eq_one (Nat.ne_of_gt f.q_pos)
  have hs : omega f ^ (f.q-j) * omega f^j = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hjq.le, hp]
  have hh : (1-omega f^(f.q-j))*omega f^j = -(1-omega f^j) := by
    linear_combination -hs
  have := congrArg norm hh
  unfold chord
  simpa only [norm_mul, norm_pow, hn, one_pow, mul_one, norm_neg] using this.symm

/-- §2 diagonal coordinates: the forward product has only the two wrap terms. -/
theorem prop1_forward_wrap_product (f : Flux) (Y : ℂ) :
    (∏ j ∈ Finset.range f.q, (1+omega f^j*Y)) = 1-(-Y)^f.q := by
  have h := X_pow_sub_C_eq_prod (omega_primitive f) f.q_pos
    (α := -Y) (a := (-Y)^f.q) rfl
  have hh := congrArg (Polynomial.eval 1) h
  simpa only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, eval_one, eval_mul,
    mul_neg, sub_neg_eq_add, one_pow] using hh.symm

/-- Section 2, diagonal-gauge paragraph before Lemma 2.2: the printed
lattice ansatz, anti-diagonal multiplier, two hops and east closing condition. -/
theorem diagonal_lattice_gauge (f : Flux) (Y XU : ℂ) (hY : Y ≠ 0)
    (a : ℤ → ℂ) (ha : ∀ j, a (j+f.q) = XU*a j) (n m : ℤ) :
    omega f ^ (-m) * BlockSteps.diagonalWave f Y a (n-1,m+1) =
        Y * BlockSteps.diagonalWave f Y a (n,m) ∧
    east (BlockSteps.diagonalWave f Y a) (n,m) =
        Y^m * omega f ^ BlockSteps.triangle m * a (n+m+1) ∧
    north f (BlockSteps.diagonalWave f Y a) (n,m) =
        Y^m * omega f ^ BlockSteps.triangle m * (omega f ^ (n+m)*Y) * a (n+m+1) ∧
    BlockSteps.diagonalWave f Y a (n+f.q,m) =
        XU * BlockSteps.diagonalWave f Y a (n,m) := by
  exact ⟨BlockSteps.diagonalWave_antidiagonal f Y hY a n m,
    BlockSteps.diagonalWave_east f Y a n m,
    BlockSteps.diagonalWave_north f Y hY a n m,
    BlockSteps.diagonalWave_closing f Y XU a ha n m⟩

/-- Section 2, diagonal model before Lemma 2.2: the reversed-basis
cut model is unitarily equivalent to an axial block with opposite wraps. -/
theorem diagonal_cut_unitary (f : Flux) :
    ∃ (b : ℝ) (F : Block f), phase ((f.q:ℝ)*b) = -1 ∧
      F.conjTranspose*F = 1 ∧
      F.conjTranspose*BlockSteps.cutHamiltonian f*F = Hblock f 0 b := by
  obtain ⟨b,hb,_,F,hunit,hconj⟩ := BlockSteps.opposite_axial_cut f
  exact ⟨b,F,hb,hunit,hconj⟩

/-- The north wrap relative to east is (-1)^(q-1) Y^q. -/
theorem prop1_forward_wrap_sum (f : Flux) (Y : ℂ) :
    (∏ j ∈ Finset.range f.q, (1+omega f^j*Y)) =
      1+(-1:ℂ)^(f.q-1)*Y^f.q := by
  have hq : f.q-1+1 = f.q := Nat.sub_add_cancel f.q_pos
  have hsign : (-1:ℂ)^f.q = -(-1:ℂ)^(f.q-1) := by
    conv_lhs => rw [← hq, pow_succ]
    ring
  rw [prop1_forward_wrap_product, neg_eq_neg_one_mul, mul_pow, hsign]
  ring

/-- A cancelled forward bond forces opposite wrap phases. -/
theorem prop1_forward_wrap_cancellation (f : Flux) (Y : ℂ)
    (hcancel : ∃ j ∈ Finset.range f.q, 1+omega f^j*Y = 0) :
    (-1:ℂ)^(f.q-1)*Y^f.q = -1 := by
  obtain ⟨j, hj, hz⟩ := hcancel
  have hprod : (∏ j ∈ Finset.range f.q, (1+omega f^j*Y)) = 0 :=
    Finset.prod_eq_zero hj hz
  rw [prop1_forward_wrap_sum] at hprod
  linear_combination hprod

/-- In a physical Bloch block opposite wraps force the trace level t to zero. -/
theorem prop1_cancelled_wrap_level (f : Flux) (a b E : ℝ)
    (hroot : (Hblock f a b).charpoly.eval (E:ℂ) = 0)
    (hcancel : phase ((f.q:ℝ)*b) = -phase a) : (P f).eval E = 0 := by
  have hc := prop1_chambers f a b E
  rw [hroot, hcancel, inv_neg] at hc
  have hP : (((P f).eval E : ℝ):ℂ) = 0 := by linear_combination -hc
  exact Complex.ofReal_eq_zero.mp hP

def pathResolvent (f : Flux) (E : ℝ) :=
  ((E • (1 : Matrix (Fin f.q) (Fin f.q) ℝ) - openPath f)⁻¹)
def firstSite (f : Flux) : Fin f.q := ⟨0, f.q_pos⟩
def lastSite (f : Flux) : Fin f.q := ⟨f.q-1, by have h := f.q_pos; omega⟩
def linkedPath (f : Flux) (link : ℝ) := openPath f +
  Matrix.single (firstSite f) (lastSite f) link

theorem path_corner_cofactor (f : Flux) (E : ℝ) :
    (E • (1 : Matrix (Fin f.q) (Fin f.q) ℝ)-openPath f).adjugate
      (firstSite f) (lastSite f) = (f.q:ℝ) := by
  have h := path_pencil_cofactor_all f.q f.q_pos (chord f) E
  change (E • (1 : Matrix (Fin f.q) (Fin f.q) ℝ)-openPath f).adjugate
    (firstSite f) (lastSite f) = ∏ j ∈ Finset.range (f.q-1), chord f (j+1) at h
  rw [prop1_chord_product] at h
  exact h

theorem path_pencil_det (f : Flux) (E : ℝ) :
    (E • (1 : Matrix (Fin f.q) (Fin f.q) ℝ)-openPath f).det = (P f).eval E := by
  rw [P, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal]

theorem prop1_corner_resolvent (f : Flux) (E : ℝ) (hE : (P f).eval E ≠ 0) :
    pathResolvent f E (firstSite f) (lastSite f) = f.q/(P f).eval E := by
  unfold pathResolvent
  rw [inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    path_corner_cofactor, path_pencil_det]
  ring

theorem path_reflection (f : Flux) :
    (openPath f).submatrix Fin.rev Fin.rev = openPath f := by
  ext i j
  change openPath f i.rev j.rev = openPath f i j
  by_cases hji : j.val = i.val+1
  · have h₁ : ¬ j.rev.val = i.rev.val+1 := by simp only [Fin.val_rev]; omega
    have h₂ : i.rev.val = j.rev.val+1 := by
      simp only [Fin.val_rev]
      have := i.isLt
      have := j.isLt
      omega
    simp only [openPath, ite_eq_right h₁, ite_eq_left h₂, ite_eq_left hji]
    have hidx : i.rev.val = f.q-j.val := by simp only [Fin.val_rev]; omega
    rw [hidx]
    exact (prop1_chord_reflection f j.val (by omega) j.isLt).symm
  · by_cases hij : i.val = j.val+1
    · have h₁ : j.rev.val = i.rev.val+1 := by
        simp only [Fin.val_rev]
        have := i.isLt
        have := j.isLt
        omega
      simp only [openPath, ite_eq_left h₁, ite_eq_right hji, ite_eq_left hij]
      have hidx : j.rev.val = f.q-i.val := by simp only [Fin.val_rev]; omega
      rw [hidx]
      exact (prop1_chord_reflection f i.val (by omega) i.isLt).symm
    · have h₁ : ¬ j.rev.val = i.rev.val+1 := by
        simp only [Fin.val_rev]
        have := i.isLt
        have := j.isLt
        omega
      have h₂ : ¬ i.rev.val = j.rev.val+1 := by
        simp only [Fin.val_rev]
        have := i.isLt
        have := j.isLt
        omega
      simp only [openPath, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right hji, ite_eq_right hij]

theorem path_adjugate_end_diagonals (f : Flux) (e : ℝ) :
    (e • (1 : Matrix (Fin f.q) (Fin f.q) ℝ)-openPath f).adjugate
      (firstSite f) (firstSite f) =
    (e • (1 : Matrix (Fin f.q) (Fin f.q) ℝ)-openPath f).adjugate
      (lastSite f) (lastSite f) := by
  let A := e • (1 : Matrix (Fin f.q) (Fin f.q) ℝ)-openPath f
  let r : Equiv.Perm (Fin f.q) := Fin.revPerm
  have hA : A.submatrix r r = A := by
    ext i j
    have hh := congrArg (fun M : Matrix (Fin f.q) (Fin f.q) ℝ => M i j) (path_reflection f)
    simpa [A, Matrix.submatrix_apply, Matrix.one_apply, r, Fin.revPerm, Fin.rev_inj] using
      congrArg (fun a : ℝ => (if i = j then e else 0)-a) hh
  have h := Matrix.adjugate_submatrix_equiv_self r A
  rw [hA] at h
  have hfirst : r (firstSite f) = lastSite f := by
    apply Fin.ext
    simp [r, Fin.revPerm, firstSite, lastSite, Fin.val_rev]
  have hd := congrArg (fun M : Matrix (Fin f.q) (Fin f.q) ℝ => M (firstSite f) (firstSite f)) h
  simpa [Matrix.submatrix_apply, hfirst] using hd

theorem path_root_derivative_ne_zero (f : Flux) (e : ℝ) (he : (P f).eval e = 0) :
    (P f).derivative.eval e ≠ 0 := by
  -- Lemma 2.2 Step 1 invokes Proposition 2.1 at the centre level.
  exact ((prop1_simple_roots f 0 (by constructor <;> norm_num)).2 e
    ((mem_levelRoots_iff f 0 e).mpr (by simpa using he))).2

theorem path_centre_simple (f : Flux) :
    (levelRoots f 0).card = f.q ∧ ∀ e ∈ levelRoots f 0,
      (P f).eval e = 4*0 ∧ (P f).derivative.eval e ≠ 0 := by
  exact prop1_simple_roots f 0 (by constructor <;> norm_num)

theorem prop1_end_probability (f : Flux) (e : ℝ) (he : (P f).eval e = 0)
    (v : Fin f.q → ℝ) (hv : (openPath f).mulVec v = e • v)
    (hn : ∑ j, (v j)^2 = 1) :
    (v (firstSite f))^2 = rootWeight f e ∧
      (v (lastSite f))^2 = rootWeight f e := by
  have hd := path_root_derivative_ne_zero f e he
  have hproj := symmetric_simple_adjugate (openPath f) (openPath_hermitian f).isSymm e he hd v hv hn
  have hco := path_corner_cofactor f e
  rw [hproj] at hco
  change (P f).derivative.eval e*v (firstSite f)*v (lastSite f) = (f.q:ℝ) at hco
  have heq := path_adjugate_end_diagonals f e
  rw [hproj, hproj] at heq
  change (P f).derivative.eval e*v (firstSite f)*v (firstSite f) =
    (P f).derivative.eval e*v (lastSite f)*v (lastSite f) at heq
  have hs : (v (firstSite f))^2 = (v (lastSite f))^2 := by
    apply (mul_left_cancel₀ hd)
    nlinarith only [heq]
  have habs : |v (lastSite f)| = |v (firstSite f)| := by
    nlinarith [sq_abs (v (firstSite f)), sq_abs (v (lastSite f)), abs_nonneg (v (firstSite f)), abs_nonneg (v (lastSite f))]
  have hp : |v (firstSite f)*v (lastSite f)| = (v (firstSite f))^2 := by
    rw [abs_mul, habs, ← pow_two, sq_abs]
  have hq : 0 < (f.q:ℝ) := by exact_mod_cast f.q_pos
  have hh := congrArg abs hco
  rw [mul_assoc, abs_mul, hp, abs_of_pos hq] at hh
  have hweight : (v (firstSite f))^2 = rootWeight f e := by
    unfold rootWeight
    apply (eq_div_iff (abs_ne_zero.mpr hd)).mpr
    linarith only [hh]
  exact ⟨hweight, hs.symm.trans hweight⟩

/-- Lemma 2.2(ii), Step 2: the directed link sits in entry (0,q-1); expanding
the determinant in that entry gives P(E) - q·link. -/
theorem prop1_directed_link (f : Flux) (link E : ℝ) :
    (linkedPath f link).charpoly.eval E = (P f).eval E - f.q*link := by
  -- Lemma 2.2, Step 2: expanding the determinant in the directed
  -- (0,q-1) entry subtracts the link strength times the opposite
  -- adjugate entry. Step 1 computed that corner cofactor as q.
  have hs : (E • (1 : Matrix (Fin f.q) (Fin f.q) ℝ) - openPath f).IsSymm :=
    (Matrix.isSymm_one.smul E).sub (openPath_hermitian f).isSymm
  have hc : (E • (1 : Matrix (Fin f.q) (Fin f.q) ℝ) - openPath f).adjugate
      (lastSite f) (firstSite f) = (f.q : ℝ) :=
    (hs.adjugate.apply (firstSite f) (lastSite f)).trans (path_corner_cofactor f E)
  rw [eval_charpoly, scalar_apply, ← smul_one_eq_diagonal]
  change (E • (1 : Matrix (Fin f.q) (Fin f.q) ℝ) -
    (openPath f + Matrix.single (firstSite f) (lastSite f) link)).det = _
  rw [sub_add_eq_sub_sub, det_sub_single, path_pencil_det, hc]
  ring

theorem prop1_centre (f : Flux) : g f 0 = 1 := by
  classical
  let hA := openPath_hermitian f
  let Q := hA.eigenvectorUnitary
  have hlevels : levelRoots f 0 = Finset.univ.image hA.eigenvalues := by
    simp [levelRoots, P, hA.roots_charpoly_eq_eigenvalues]
    ext z
    simp
  have hinj : Function.Injective hA.eigenvalues := by
    have hc := (path_centre_simple f).1
    rw [hlevels] at hc
    have hi := Finset.card_image_iff.mp (hc.trans (Fintype.card_fin f.q).symm)
    exact fun i j hij => hi (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hnorm (i : Fin f.q) : ∑ j, (hA.eigenvectorBasis i j)^2 = 1 := by
    have hh := congrArg (fun M : Matrix (Fin f.q) (Fin f.q) ℝ => M i i)
      (Unitary.coe_star_mul_self Q)
    simpa [Q, Matrix.mul_apply, Matrix.star_apply, pow_two] using hh
  have hend (i : Fin f.q) : rootWeight f (hA.eigenvalues i) =
      (hA.eigenvectorBasis i (firstSite f))^2 := by
    have he : (P f).eval (hA.eigenvalues i) = 0 := by
      have hm : hA.eigenvalues i ∈ levelRoots f 0 := by
        rw [hlevels]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      simpa using (mem_levelRoots_iff f 0 _).mp hm
    exact (prop1_end_probability f _ he _ (hA.mulVec_eigenvectorBasis i) (hnorm i)).1.symm
  unfold g
  rw [hlevels, Finset.sum_image (by intro i hi j hj hij; exact hinj hij)]
  simp_rw [hend]
  have hh := congrArg (fun M : Matrix (Fin f.q) (Fin f.q) ℝ => M (firstSite f) (firstSite f))
    (Unitary.coe_mul_star_self Q)
  simpa [Q, Matrix.mul_apply, Matrix.star_apply, pow_two] using hh
theorem prop1_convex (f : Flux) : ConvexOn ℝ band (g f) := by
  exact density_convex_of_roots f (prop1_polynomial f).2.1 (prop1_simple_roots f)
theorem odd_polynomial (f : Flux) (hq : Odd f.q) :
    (P f).comp (-X) = -P f := by
  apply Polynomial.funext
  intro E
  simp [(prop1_polynomial f).2.2, hq.neg_one_pow]

theorem odd_derivative_even (f : Flux) (hq : Odd f.q) (e : ℝ) :
    (P f).derivative.eval (-e) = (P f).derivative.eval e := by
  have hd := congrArg Polynomial.derivative (odd_polynomial f hq)
  simp only [derivative_comp, derivative_neg, derivative_X] at hd
  have he := congrArg (Polynomial.eval e) hd
  simpa using he

theorem prop1_odd_even (f : Flux) (hq : Odd f.q) (x : ℝ) : g f (-x) = g f x := by
  classical
  unfold g
  apply Finset.sum_bij (fun e _ => -e)
  · intro e he
    rw [mem_levelRoots_iff] at he ⊢
    rw [(prop1_polynomial f).2.2, hq.neg_one_pow, he]
    ring
  · intro e he e' he' h
    exact neg_injective h
  · intro e he
    refine ⟨-e, ?_, neg_neg e⟩
    rw [mem_levelRoots_iff] at he ⊢
    rw [(prop1_polynomial f).2.2, hq.neg_one_pow, he]
    ring
  · intro e he
    simp only [rootWeight, odd_derivative_even f hq]
theorem prop1_odd_lower (f : Flux) (hq : Odd f.q) (x : ℝ) (hx : x ∈ band) :
    1 ≤ g f x := by
  have hnx : -x ∈ band := by
    change -1 < -x ∧ -x < 1
    have := hx.1
    have := hx.2
    constructor <;> linarith
  have h := (prop1_convex f).2 hx hnx (show 0 ≤ (1/2:ℝ) by norm_num)
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  have hz : (1/2:ℝ) • x + (1/2:ℝ) • (-x) = 0 := by simp
  rw [hz, prop1_centre, prop1_odd_even f hq] at h
  simp only [smul_eq_mul] at h
  linarith

theorem density_nonnegative (f : Flux) (x : ℝ) : 0 ≤ g f x := by
  classical
  exact Finset.sum_nonneg (fun e _ => div_nonneg (Nat.cast_nonneg _) (abs_nonneg _))

/-! Proposition 9.2: the fold is a concrete measure, not an assumed probability. -/
structure FoldFacts (f : Flux) : Prop where
  probability : fold f Set.univ = 1
  supported : fold f (closedBandᶜ) = 0
  representation : ∀ x ∈ band, g f x = foldTransform (fold f) x
  edge_limits :
    Tendsto (weightedHeight f) (𝓝[<] (1:ℝ)) (𝓝 (edgeHeight f true)) ∧
    Tendsto (weightedHeight f) (𝓝[>] (-1:ℝ)) (𝓝 (edgeHeight f false))
  atoms : fold f {(-1:ℝ)} = ENNReal.ofReal (edgeHeight f false/2) ∧
    fold f {(1:ℝ)} = ENNReal.ofReal (edgeHeight f true/2)

theorem prop2_fold_support (f : Flux) : fold f closedBandᶜ = 0 := by
  have hd : densityMeasure (foldDensity f) closedBandᶜ = 0 := by
    apply FoldProofs.density_support
    intro x hx
    simp [foldDensity, not_lt.mpr hx]
  simpa [fold, Measure.add_apply, Measure.smul_apply, closedBand] using hd

theorem prop2_fold_atoms (f : Flux) :
    fold f {(-1:ℝ)} = ENNReal.ofReal (edgeHeight f false/2) ∧
      fold f {(1:ℝ)} = ENNReal.ofReal (edgeHeight f true/2) := by
  constructor
  · simp [fold, densityMeasure, Measure.add_apply,
      withDensity_apply _ (measurableSet_singleton (-1:ℝ))]
    norm_num [Pi.single_apply]
  · simp [fold, densityMeasure, Measure.add_apply,
      withDensity_apply _ (measurableSet_singleton (1:ℝ))]
    norm_num [Pi.single_apply]

/-- Proposition 9.2 Step 2e: Rolle exhausts the simple critical points;
the unique critical point before the next root has strictly inward curvature. -/
theorem prop2_edge_turns_inward (f : Flux) (s e : ℝ) (hs : s = 1 ∨ s = -1)
    (he : (P f).eval e = 4*s) (hd : (P f).derivative.eval e = 0) :
    s*(P f).derivative.derivative.eval e < 0 := by
  exact EdgeSteps.touch_curvature_from_rolle f (prop1_polynomial f).2.1
    (path_centre_simple f) s e hs.symm he hd

/-- Proposition 9.2: inward stationary roots cannot contribute just
outside an edge. The remaining roots have a uniform derivative lower bound,
so the exterior density is bounded near each of the two band edges. -/
theorem prop2_exterior_edge_bound (f : Flux) (s : ℝ) (hs : s=1 ∨ s=-1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 s, 1 < s*y → g f y ≤ C := by
  have hdegree : 0 < (P f).natDegree := by rw [(prop1_polynomial f).2.1]; exact f.q_pos
  obtain ⟨c, hc, hnear⟩ := FoldProofs.exterior_edge_derivative_bound (P f) hdegree s hs
    (fun e he hd => prop2_edge_turns_inward f s e hs he hd)
  have hqpos : 0 < (f.q:ℝ) := by exact_mod_cast f.q_pos
  refine ⟨(f.q:ℝ)^2/c, by positivity, hnear.mono ?_⟩
  intro y hy hsy
  have hcard : (levelRoots f y).card ≤ f.q := by
    calc
      _ ≤ (P f-C (4*y)).roots.card := Multiset.toFinset_card_le _
      _ ≤ (P f-C (4*y)).natDegree := Polynomial.card_roots' _
      _ = f.q := natDegree_sub_C.trans (prop1_polynomial f).2.1
  unfold g
  calc
    _ ≤ ∑ e ∈ levelRoots f y, (f.q:ℝ)/c := by
      apply Finset.sum_le_sum
      intro e he
      unfold rootWeight
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hc
        (hy hsy e ((mem_levelRoots_iff f y e).mp he)).le
    _ = ((levelRoots f y).card:ℝ)*((f.q:ℝ)/c) := by simp
    _ ≤ (f.q:ℝ)*((f.q:ℝ)/c) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (by positivity)
    _ = _ := by ring

/-- A coarse polynomial tail bound for the exterior density, used for its
integrability in Proposition 9.2. -/
theorem prop2_exterior_tail_bound (f : Flux) :
    ∃ T C : ℝ, 0 < T ∧ 0 < C ∧ ∀ y : ℝ, T ≤ |y| → g f y ≤ C := by
  have hdegree := (prop1_polynomial f).2.1
  have hd : (P f).derivative ≠ 0 := derivative_ne_zero.mpr (by
    rw [hdegree]
    exact Nat.ne_of_gt f.q_pos)
  obtain ⟨T, c, hT, hc, hfar⟩ := FoldProofs.large_level_derivative_bound (P f) hd
  have hqpos : 0 < (f.q:ℝ) := by exact_mod_cast f.q_pos
  refine ⟨T, (f.q:ℝ)^2/c, hT, by positivity, ?_⟩
  intro y hy
  exact FoldProofs.density_bound_of_derivatives f hdegree y c hc (fun e he =>
    hfar y hy e ((mem_levelRoots_iff f y e).mp he))

/-- Proposition 9.2, Steps 1–3: the exterior density is integrable against the
exterior weight, as the coarea formula across the gaps and dominated convergence
at bounded height require. The bounds near the two edges (inward curvature by
Rolle), local coarea integrability and the polynomial tail bound give an
absolute majorant. -/
theorem prop2_exterior_finiteness (f : Flux) :
    IntegrableOn (fun s => FoldProofs.exteriorWeight s*g f s) exterior := by
  have hp : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 (1:ℝ), 1 < y → g f y ≤ C := by
    simpa only [one_mul] using prop2_exterior_edge_bound f 1 (Or.inl rfl)
  have hm : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 (-1:ℝ), 1 < -y → g f y ≤ C := by
    simpa only [neg_one_mul] using prop2_exterior_edge_bound f (-1) (Or.inr rfl)
  obtain ⟨ε, C, hε, hC, hedge⟩ := FoldProofs.exterior_near_edges_bound (g f) hp hm
  obtain ⟨T, D, hT, hD, htail⟩ := prop2_exterior_tail_bound f
  exact FoldProofs.exterior_weighted_integrable (g f)
    (density_measurable f (prop1_polynomial f).2.1) (density_nonnegative f)
    (FoldProofs.density_integrableOn_Icc f (prop1_polynomial f).2.1)
    ε C T D hε hC hT hD hedge htail

theorem prop2_fold_density_integrable (f : Flux) : Integrable (foldDensity f) :=
  FoldProofs.reciprocal_density_integrable (g f) (prop2_exterior_finiteness f)

theorem prop2_fold_finite (f : Flux) : IsFiniteMeasure (fold f) := by
  haveI : IsFiniteMeasure (densityMeasure (foldDensity f)) :=
    isFiniteMeasure_withDensity_ofReal (prop2_fold_density_integrable f).hasFiniteIntegral
  haveI : IsFiniteMeasure (ENNReal.ofReal (edgeHeight f false/2) • Measure.dirac (-1:ℝ)) :=
    (Measure.dirac (-1:ℝ)).smul_finite ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure (ENNReal.ofReal (edgeHeight f true/2) • Measure.dirac (1:ℝ)) :=
    (Measure.dirac (1:ℝ)).smul_finite ENNReal.ofReal_ne_top
  unfold fold
  infer_instance

/-- Proposition 9.2 Step 3: the reciprocal exterior density is supported
in the open band, before the two touching-tip Dirac masses are added. -/
theorem prop2_fold_density_support (f : Flux) : densityMeasure (foldDensity f) bandᶜ=0 := by
  have hs : MeasurableSet bandᶜ := measurableSet_Ioo.compl
  rw [densityMeasure, withDensity_apply _ hs]
  calc
    _ = ∫⁻ lam in bandᶜ, (0:ℝ≥0∞) := by
      apply setLIntegral_congr_fun hs
      intro lam hlam
      have hl : ¬|lam| < 1 := fun hh => hlam (abs_lt.mp hh)
      simp [foldDensity, hl]
    _ = 0 := by simp

theorem prop2_exterior_height_continuous (f : Flux) :
    ContinuousOn (FoldProofs.continuousFoldHeight (densityMeasure (foldDensity f))) closedBand := by
  haveI : IsFiniteMeasure (densityMeasure (foldDensity f)) :=
    isFiniteMeasure_withDensity_ofReal (prop2_fold_density_integrable f).hasFiniteIntegral
  exact FoldProofs.continuousFoldHeight_continuousOn _ (prop2_fold_density_support f)

theorem prop2_exterior_height_endpoints (f : Flux) :
    FoldProofs.continuousFoldHeight (densityMeasure (foldDensity f)) (-1)=0 ∧
      FoldProofs.continuousFoldHeight (densityMeasure (foldDensity f)) 1=0 :=
  FoldProofs.continuousFoldHeight_endpoints _

/-- Proposition 9.2, Step 3 assembly: given the continuous exterior
height and two affine endpoint terms, bounded-kernel dominated convergence
determines the limiting heights, their half-height atoms and the transform;
the centre sum rule gives unit mass. The input is supplied by the energy
contour in `EdgeSteps.contour_fold_facts`. -/
theorem prop2_of_affine_remainder (f : Flux) (a b : ℝ)
    (hrem : ∀ x ∈ band, weightedHeight f x =
      FoldProofs.continuousFoldHeight (densityMeasure (foldDensity f)) x+a+b*x) : FoldFacts f := by
  let μ := densityMeasure (foldDensity f)
  let K := FoldProofs.continuousFoldHeight μ
  haveI : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal
    (prop2_fold_density_integrable f).hasFiniteIntegral
  haveI := prop2_fold_finite f
  have hK : ContinuousOn K closedBand := prop2_exterior_height_continuous f
  have hends : K (-1)=0 ∧ K 1=0 := prop2_exterior_height_endpoints f
  have hA : ContinuousOn (fun x => K x+a+b*x) closedBand :=
    (hK.add continuousOn_const).add (continuousOn_const.mul continuousOn_id)
  have hlim (s : ℝ) (hs : s ∈ closedBand) :
      Tendsto (weightedHeight f) (𝓝[band] s) (𝓝 (K s+a+b*s)) := by
    have ht := (hA s hs).tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    exact ht.congr' ((show ∀ᶠ x in 𝓝[band] s, x ∈ band from self_mem_nhdsWithin).mono
      fun x hx => (hrem x hx).symm)
  have hp : Tendsto (weightedHeight f) (𝓝[<] (1:ℝ)) (𝓝 (a+b)) := by
    simpa only [band, nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (-1:ℝ)<1),
      hends.2, zero_add, mul_one] using hlim 1 (by constructor <;> norm_num)
  have hm : Tendsto (weightedHeight f) (𝓝[>] (-1:ℝ)) (𝓝 (a-b)) := by
    simpa only [band, nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (-1:ℝ)<1),
      hends.1, zero_add, mul_neg_one, sub_eq_add_neg] using hlim (-1) (by constructor <;> norm_num)
  have hep : edgeHeight f true=a+b := by simpa only [edgeHeight, ite_true] using hp.limUnder_eq
  have hem : edgeHeight f false=a-b := by simpa [edgeHeight] using hm.limUnder_eq
  have hnonneg : ∀ x, 0 ≤ weightedHeight f x := fun x =>
    mul_nonneg (Real.sqrt_nonneg _) (density_nonnegative f x)
  have hap : 0 ≤ a+b := ge_of_tendsto hp (Eventually.of_forall hnonneg)
  have ham : 0 ≤ a-b := ge_of_tendsto hm (Eventually.of_forall hnonneg)
  have hrepr (x : ℝ) (hx : x ∈ band) : g f x=foldTransform (fold f) x := by
    have ha : ∀ᵐ lam ∂μ, lam ∈ band := mem_ae_iff.mpr (prop2_fold_density_support f)
    have hi : Integrable (fun lam => FoldProofs.heightKernel lam x) μ := by
      apply (integrable_const (2:ℝ)).mono'
        (by
          exact (by unfold FoldProofs.heightKernel; fun_prop : Measurable
            (fun lam => FoldProofs.heightKernel lam x)).aestronglyMeasurable)
      filter_upwards [ha] with lam hl
      simpa only [Real.norm_eq_abs] using FoldProofs.heightKernel_bound lam x hl ⟨hx.1.le,hx.2.le⟩
    have him : Integrable (fun lam => FoldProofs.heightKernel lam x)
        (ENNReal.ofReal (edgeHeight f false/2) • Measure.dirac (-1:ℝ)) :=
      (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
    have hip : Integrable (fun lam => FoldProofs.heightKernel lam x)
        (ENNReal.ofReal (edgeHeight f true/2) • Measure.dirac (1:ℝ)) :=
      (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
    have hkm : FoldProofs.heightKernel (-1) x=1-x := by
      unfold FoldProofs.heightKernel
      simp only [neg_one_mul, sub_neg_eq_add]
      apply (div_eq_iff (by linarith [hx.1] : 1+x ≠ 0)).mpr
      ring
    have hkp : FoldProofs.heightKernel 1 x=1+x := by
      unfold FoldProofs.heightKernel
      simp only [one_mul]
      apply (div_eq_iff (by linarith [hx.2] : 1-x ≠ 0)).mpr
      ring
    have hfull : FoldProofs.continuousFoldHeight (fold f) x=weightedHeight f x := by
      rw [FoldProofs.continuousFoldHeight, fold, integral_add_measure
        (integrable_add_measure.mpr ⟨hi,him⟩) hip, integral_add_measure hi him,
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        hem, hep, ENNReal.toReal_ofReal (div_nonneg ham (by norm_num)),
        ENNReal.toReal_ofReal (div_nonneg hap (by norm_num)), smul_eq_mul, smul_eq_mul, hkm, hkp, hrem x hx]
      change K x+(a-b)/2*(1-x)+(a+b)/2*(1+x)=K x+a+b*x
      ring
    have hs : Real.sqrt (1-x^2) ≠ 0 := (Real.sqrt_pos.mpr (by
      nlinarith [(sq_lt_one_iff_abs_lt_one x).mpr (abs_lt.mpr hx)])).ne'
    apply mul_left_cancel₀ hs
    change weightedHeight f x=Real.sqrt (1-x^2)*foldTransform (fold f) x
    rw [← FoldProofs.continuousFoldHeight_eq_weighted (fold f) x hx, hfull]
  have hprob : fold f univ=1 := by
    have h0 := (hrepr 0 (by constructor <;> norm_num)).symm
    rw [prop1_centre] at h0
    have hh : (fold f univ).toReal=1 := by simpa [foldTransform, measureReal_def] using h0
    rw [← ENNReal.ofReal_toReal (measure_lt_top (fold f) univ).ne, hh]
    simp
  refine ⟨hprob, prop2_fold_support f, hrepr, ?_, prop2_fold_atoms f⟩
  rw [hep, hem]
  exact ⟨hp,hm⟩

theorem prop2_central_touch (f : Flux) (hq : Even f.q) :
    (P f).eval 0 = 4*chi f ∧ (P f).derivative.eval 0 = 0 ∧
      (P f).derivative.derivative.eval 0 ≠ 0 := by
  -- Lemma 2.2 Step 4: Rolle exhaustion gives the simple central maximum.
  have hvalue := FoldProofs.central_value f hq
  have heven : (P f).comp (-X) = P f := by
    apply Polynomial.funext
    intro E
    simp [(prop1_polynomial f).2.2, hq.neg_one_pow]
  have hd : (P f).derivative.eval 0 = 0 := by
    have hh := congrArg (fun p : ℝ[X] => p.derivative.eval 0) heven
    simp only [derivative_comp, derivative_neg, derivative_X, eval_mul,
      eval_comp, eval_neg, eval_X, neg_zero, eval_one, mul_neg_one] at hh
    linarith
  refine ⟨hvalue, hd, ?_⟩
  have hh := BlockSteps.central_second_neg f hq heven
    (prop1_polynomial f).2.1 (path_centre_simple f)
  exact (mul_ne_zero_iff.mp hh.ne).2

theorem prop2_reference_support_atoms : referenceFold closedBandᶜ = 0 ∧
    referenceFold {(-1:ℝ)} = 0 ∧ referenceFold {(1:ℝ)} = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · apply FoldProofs.density_support
    intro x hx
    simp [not_lt.mpr hx]
  · simp [referenceFold, densityMeasure, withDensity_apply _ (measurableSet_singleton (-1:ℝ))]
  · simp [referenceFold, densityMeasure, withDensity_apply _ (measurableSet_singleton (1:ℝ))]

/-- Proposition 9.4: independent fair sign and quarter angles; the
conditional and marginal sine substitutions identify the explicit density,
and the sign/tangent/elliptic averages give its transform. -/
theorem prop2_reference : referenceFold Set.univ = 1 ∧
    referenceFold (closedBandᶜ) = 0 ∧ referenceFold {(-1:ℝ)} = 0 ∧
      referenceFold {(1:ℝ)} = 0 ∧ ∀ x ∈ band, M x = foldTransform referenceFold x := by
  exact ⟨EdgeSteps.reference_probability,prop2_reference_support_atoms.1,
    prop2_reference_support_atoms.2.1,prop2_reference_support_atoms.2.2,
    fun x hx => EdgeSteps.reference_representation x (abs_lt.mpr hx)⟩

theorem reference_log_bound : ∃ C : ℝ, 0 < C ∧
    ∀ x ∈ band, |M x| ≤ C*(1+|Real.log (1-|x|)|) := by
  exact FoldProofs.logarithmic_bound

theorem reference_positive (x : ℝ) (hx : x ∈ band) : 0 < M x := by
  exact FoldProofs.reference_positive x hx

theorem reference_returns (x : ℝ) (hx : x ∈ band) :
    HasSum (fun d : ℕ => (returnCount d : ℝ)*(x/4)^d) (M x) := by
  exact FoldProofs.returns x hx

theorem reference_band_integral : 4*(∫ x in (-1:ℝ)..1, M x) = target := by
  exact FoldProofs.reference_band_integral

theorem finite_level_null (f : Flux) (x : ℝ) :
    volume {E : ℝ | (P f).eval E = 4*x} = 0 := by
  have hfinite := Polynomial.finite_setOfPred_isRoot (level_polynomial_ne_zero f x)
  have heq : {E : ℝ | (P f).eval E = 4*x} = {E | (P f-C (4*x)).IsRoot E} := by
    ext E
    simp [Polynomial.IsRoot, sub_eq_zero]
  rw [heq]
  exact hfinite.measure_zero volume

end HarperSquare
