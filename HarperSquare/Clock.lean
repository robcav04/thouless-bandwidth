import HarperSquare.EdgeSteps.EnergyPrerequisites
import HarperSquare.StopProofs.Reciprocity
import HarperSquare.StopProofs.TickAlgebra
import HarperSquare.StopProofs.TickDet
import HarperSquare.StopProofs.Compression
import HarperSquare.StopProofs.OneSite
import HarperSquare.StopProofs.FiniteRoots
import HarperSquare.StopProofs.TickAnalytic
import HarperSquare.StopProofs.Schur
import HarperSquare.StopProofs.JointTick
import HarperSquare.StopProofs.StopLinear
import HarperSquare.StopProofs.RootImplicit
import HarperSquare.StopProofs.StopLimit
import HarperSquare.StopProofs.RunningAnalytic
import HarperSquare.StopProofs.PeriodicCharts
import HarperSquare.StopProofs.AnalyticBranches
import HarperSquare.StopProofs.ClockPresheaf
import HarperSquare.StopProofs.PositiveContinuation
import HarperSquare.StopProofs.RootSums
import HarperSquare.StopProofs.MeasurementCalculus
import HarperSquare.StopProofs.JointEnumeration
import HarperSquare.WalkSteps.DeterminantPhase
import HarperSquare.WalkSteps.StoppedMatrices
import HarperSquare.WalkSteps.JointSlope
import HarperSquare.WalkSteps.PhaseExpansion
import HarperSquare.WalkSteps.AnalyticBranchTime
import HarperSquare.WalkSteps.RunningCount
import HarperSquare.WalkSteps.RunningCalculus
import HarperSquare.WalkSteps.RunningContinuation
import HarperSquare.StopProofs.ClockFourier
import Mathlib.Dynamics.PeriodicPts.Lemmas
import HarperSquare.RowProofs.Residues
import HarperSquare.RowProofs.Algebra
import HarperSquare.RowProofs.Frames
import HarperSquare.RowProofs.Trace
import HarperSquare.RowProofs.Spectral
import HarperSquare.RowProofs.Unitary
import HarperSquare.RowProofs.Analytic
import HarperSquare.RowProofs.Cuts
import HarperSquare.RowProofs.PhysicalFrame
import HarperSquare.RowProofs.Channel
import HarperSquare.RowProofs.Characteristic
import HarperSquare.RowProofs.Continuity
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

noncomputable section
open scoped ENNReal NNReal ComplexConjugate Topology
open scoped Matrix.Norms.Elementwise
open MeasureTheory Filter Set Matrix Polynomial
namespace HarperSquare

/-! §§3.1–3.2 and the diagonal-transfer results. The momentum is the physical layer momentum. -/
theorem tick_unitary (f : Flux) (a b k : ℝ) :
    (tick f a b k).conjTranspose * tick f a b k = 1 := by
  exact StopProofs.tick_unitary f a b k
theorem tick_det (f : Flux) (a b k : ℝ) : (tick f a b k).det = 1 := by
  -- §3.1: both swaps are traceless; the on-site exchange has det one.
  exact StopProofs.tick_det f a b k

/-- Equation (3.1): the existing tick is exactly the product of matrix exponentials. -/
theorem tick_exponential (f : Flux) (a b k : ℝ) :
    tick f a b k =
      NormedSpace.exp ((((k/2:ℝ):ℂ)*Complex.I) • swap f (blockU f a)) *
      NormedSpace.exp ((((k/2:ℝ):ℂ)*Complex.I) • swap f (blockV f b)) *
      ((-Complex.I) • swap f 1) := by
  rw [WalkSteps.pulse_exponential f _ k (StopProofs.blockU_unitary f a),
    WalkSteps.pulse_exponential f _ k (StopProofs.blockV_unitary f b)]
  rfl

/-- §3.1: the full stopped matrix identities, for arbitrary wraps. -/
theorem tick_stopped_identities (f : Flux) (a b : ℝ) :
    tick f a b 0*tick f a b 0= -1 ∧
    tick f a b Real.pi*tick f a b Real.pi=(-(omega f)⁻¹) • 1 ∧
    ∀ k : ℝ, k=0 ∨ k=Real.pi →
      WalkSteps.channelSign f*tick f a b k*WalkSteps.channelSign f= -tick f a b k := by
  exact ⟨WalkSteps.tick_zero_square f a b, WalkSteps.tick_pi_square f a b,
    fun k hk => WalkSteps.stopped_chiral f a b k hk⟩

/-- Isometric inclusion of the s-eigenspace of the site swap (s = ±1).
The tick eigenvalue on this space at k=0 is -i s. -/
def siteInclusion (f : Flux) (s : ℂ) : Matrix (Bool × Fin f.q) (Fin f.q) ℂ :=
  fun i j => if i.2 = j then (if i.1 then s else 1)/(Real.sqrt 2 : ℂ) else 0
def siteCompression (f : Flux) (s : ℂ)
    (A : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ) : Block f :=
  (siteInclusion f s).conjTranspose * A * siteInclusion f s
def tickDerivative (f : Flux) (a b : ℝ) := deriv (tick f a b) 0
def stopPencil (f : Flux) (a b : ℝ) (s z : ℂ) (k : ℝ) :=
  let A := z • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ) - tick f a b k
  siteCompression f s A -
    ((siteInclusion f s).conjTranspose * A * siteInclusion f (-s)) *
      (siteCompression f (-s) A)⁻¹ *
      ((siteInclusion f (-s)).conjTranspose * A * siteInclusion f s)
def dividedStopBlock (f : Flux) (a b : ℝ) (s : ℂ) (e k : ℝ) : Block f :=
  (4/(k : ℂ)) • stopPencil f a b s (-Complex.I*s+(k*e/4 : ℝ)) k
theorem prop3_tick_derivative (f : Flux) (a b : ℝ) :
    tickDerivative f a b =
      (1/2 : ℂ) • ((swap f (blockU f a) + swap f (blockV f b)) * swap f 1) := by
  exact (StopProofs.tick_derivative f a b).deriv
theorem prop3_compression (f : Flux) (a b : ℝ) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (siteInclusion f s).conjTranspose * siteInclusion f s = 1 ∧
    siteCompression f s (tick f a b 0) = (-Complex.I*s) • (1 : Block f) ∧
    siteCompression f s (tickDerivative f a b) = (1/4 : ℂ) • Hblock f a b := by
  have hi : siteInclusion f s = StopProofs.inclusion f s := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hi]
    exact StopProofs.inclusion_isometry f s hs
  · have he : swap f 1 * siteInclusion f s = s • siteInclusion f s :=
      StopProofs.site_inclusion_eigen f s hs
    simp only [siteCompression, tick, StopProofs.pulse_zero, one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.mul_assoc, he, Matrix.mul_smul, hi, StopProofs.inclusion_isometry f s hs, smul_smul]
  · rw [siteCompression, prop3_tick_derivative]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add]
    rw [hi, StopProofs.pair_compression f s hs (blockU f a),
      StopProofs.pair_compression f s hs (blockV f b)]
    unfold Hblock
    module
/-- Proposition 3.1: invert the opposite polarization and divide the
Schur complement by k/4; its analytic value at zero is EI-Hblock. -/
theorem prop3_divided_block (f : Flux) (a b e : ℝ) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    IsUnit (siteCompression f (-s)
      ((-Complex.I*s) • (1 : Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ) - tick f a b 0)) ∧
    Tendsto (dividedStopBlock f a b s e) (𝓝[≠] (0 : ℝ))
      (𝓝 ((e : ℂ) • (1 : Block f) - Hblock f a b)) ∧
    ∃ A : ℝ × ℝ → Block f, AnalyticAt ℝ A (0,e) ∧
      A (0,e) = (e : ℂ) • (1 : Block f) - Hblock f a b ∧
      ∀ᶠ ke in 𝓝 (0,e), ke.1 ≠ 0 →
        A ke = dividedStopBlock f a b s ke.2 ke.1 := by
  let J := siteInclusion f s
  let Q := siteInclusion f (-s)
  let W := tick f a b 0
  let T := dslope (tick f a b) 0
  have hsneg : -s=1 ∨ -s= -1 := by rcases hs with rfl | rfl <;> simp
  have hJJ : J.conjTranspose*J=1 := (prop3_compression f a b s hs).1
  have hQQ : Q.conjTranspose*Q=1 := (prop3_compression f a b (-s) hsneg).1
  have hJQ : J.conjTranspose*Q=0 := StopProofs.inclusion_orthogonal f s hs
  have hQJ : Q.conjTranspose*J=0 := by
    change (StopProofs.inclusion f (-s)).conjTranspose*StopProofs.inclusion f s=0
    simpa only [neg_neg] using StopProofs.inclusion_orthogonal f (-s) hsneg
  have hsite (r : ℂ) (hr : r=1 ∨ r= -1) :
      W*siteInclusion f r=(-Complex.I*r) • siteInclusion f r := by
    dsimp [W]
    simp only [tick, StopProofs.pulse_zero, one_mul, Matrix.smul_mul]
    rw [show swap f 1*siteInclusion f r=r • siteInclusion f r from
      StopProofs.site_inclusion_eigen f r hr, smul_smul]
  have hWpp : StopProofs.compress J J W=(-Complex.I*s) • (1:Block f) :=
    (prop3_compression f a b s hs).2.1
  have hWqq : StopProofs.compress Q Q W=(Complex.I*s) • (1:Block f) := by
    change siteCompression f (-s) (tick f a b 0)=(Complex.I*s) • (1:Block f)
    simpa using (prop3_compression f a b (-s) hsneg).2.1
  have hWpq : StopProofs.compress J Q W=0 := by
    rw [StopProofs.compress, Matrix.mul_assoc, hsite (-s) hsneg, Matrix.mul_smul, hJQ, smul_zero]
  have hWqp : StopProofs.compress Q J W=0 := by
    rw [StopProofs.compress, Matrix.mul_assoc, hsite s hs, Matrix.mul_smul, hQJ, smul_zero]
  have hsep : (-Complex.I*s)-(Complex.I*s)≠0 := by
    rcases hs with rfl | rfl <;> norm_num [Complex.ext_iff]
  have hGzero : siteCompression f (-s)
      ((-Complex.I*s) • (1:Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)-W)=
      ((-Complex.I*s)-(Complex.I*s)) • (1:Block f) := by
    change StopProofs.compress Q Q _=_
    rw [StopProofs.compress_sub, StopProofs.compress_smul, StopProofs.compress_one, hQQ, hWqq]
    module
  have hunit : IsUnit (siteCompression f (-s)
      ((-Complex.I*s) • (1:Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ)-W)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [hGzero, Matrix.det_smul, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hsep)
  obtain ⟨A,hA,hAz,hAe⟩ := StopProofs.analytic_divided_schur J Q W T
    (StopProofs.tick_dslope_analytic f a b) (-Complex.I*s) (Complex.I*s) hsep
    hJJ hQQ hJQ hQJ hWpp hWqq hWpq hWqp e
  have hW (k : ℝ) : W+(k:ℂ) • T k=tick f a b k := by
    have h := sub_smul_dslope (tick f a b) 0 k
    simp only [sub_zero] at h
    have hr : (k:ℂ) • T k=k • T k := by
      ext i j
      simp [Matrix.smul_apply, Complex.real_smul]
    rw [hr, h]
    dsimp [W]
    abel
  have hmatch (k E : ℝ) (hk : k≠0) : A (k,E)=dividedStopBlock f a b s E k := by
    rw [hAe k E hk, hW]
    rfl
  have hTzero : T 0=tickDerivative f a b := by
    simp only [T, tickDerivative, dslope_same]
    rfl
  have hCT : StopProofs.compress J J (T 0)=(1/4:ℂ) • Hblock f a b := by
    rw [hTzero]
    exact (prop3_compression f a b s hs).2.2
  have hAz' : A (0,e)=(e:ℂ) • (1:Block f)-Hblock f a b := by
    rw [hAz,hCT]
    norm_num [smul_smul]
  refine ⟨hunit, ?_, A, hA, hAz', ?_⟩
  · have hm : ContinuousAt (fun k : ℝ => (k,e)) 0 := continuousAt_id.prodMk continuousAt_const
    have hc : ContinuousAt (fun k : ℝ => A (k,e)) 0 :=
      hA.continuousAt.comp_of_eq hm rfl
    have hl := hc.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    change Tendsto (fun k : ℝ => A (k,e)) (𝓝[≠] (0:ℝ)) (𝓝 (A (0,e))) at hl
    rw [hAz'] at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact hmatch k e (by simpa using hk)
  · exact Eventually.of_forall (fun ke hk => by simpa using hmatch ke.1 ke.2 hk)

set_option maxHeartbeats 1600000 in
/-- Proposition 3.1: the joint divided Schur block at simple energy roots. -/
theorem prop3_joint_divided_block (f : Flux) (s : ℂ) (hs : s=1 ∨ s= -1)
    (t e : ℝ) (ht : |t|<4) :
    ∃ A : (ℝ × ℝ) × ℂ → Block f,
      AnalyticAt ℝ A ((0,t),(e:ℂ)) ∧
      (∀ v : ℝ, ∀ E : ℂ, A ((0,v),E)=E • 1-
        Hblock f (Real.arccos (v/4)) (Real.arccos (v/4)/f.q)) ∧
      (∀ p : (ℝ × ℝ) × ℂ, p.1.1≠0 →
        A p=(4/(p.1.1:ℂ)) • stopPencil f (Real.arccos (p.1.2/4))
          (Real.arccos (p.1.2/4)/f.q) s (-Complex.I*s+(p.1.1:ℂ)*p.2/4) p.1.1) ∧
      ∀ᶠ p in 𝓝 ((0,t),(e:ℂ)), (A p).det=0 →
        (tiedTick f p.1.1 p.1.2).charpoly.eval
          (-Complex.I*s+(p.1.1:ℂ)*p.2/4)=0 := by
  let J := siteInclusion f s
  let Q := siteInclusion f (-s)
  let W := (-Complex.I) • swap f 1
  let T : (ℝ × ℝ) × ℂ → Matrix (Bool × Fin f.q) (Bool × Fin f.q) ℂ :=
    fun p => StopProofs.tickQuotient f (Real.arccos (p.1.2/4))
      (Real.arccos (p.1.2/4)/f.q) p.1.1
  let κ : (ℝ × ℝ) × ℂ → ℂ := fun p => p.1.1
  let ε : (ℝ × ℝ) × ℂ → ℂ := fun p => p.2
  let A := fun p => StopProofs.schurExtension J Q W (T p) (-Complex.I*s) (κ p) (ε p)
  have hsneg : -s=1 ∨ -s= -1 := by rcases hs with rfl | rfl <;> simp
  have hJJ : J.conjTranspose*J=1 := StopProofs.inclusion_isometry f s hs
  have hQQ : Q.conjTranspose*Q=1 := StopProofs.inclusion_isometry f (-s) hsneg
  have hJQ : J.conjTranspose*Q=0 := StopProofs.inclusion_orthogonal f s hs
  have hQJ : Q.conjTranspose*J=0 := by
    change (StopProofs.inclusion f (-s)).conjTranspose*StopProofs.inclusion f s=0
    simpa using StopProofs.inclusion_orthogonal f (-s) hsneg
  have hsite (r : ℂ) (hr : r=1 ∨ r= -1) :
      W*siteInclusion f r=(-Complex.I*r) • siteInclusion f r := by
    dsimp [W]
    rw [Matrix.smul_mul, show swap f 1*siteInclusion f r=r • siteInclusion f r from
      StopProofs.site_inclusion_eigen f r hr, smul_smul]
  have hWpp : StopProofs.compress J J W=(-Complex.I*s) • (1:Block f) := by
    rw [StopProofs.compress,Matrix.mul_assoc,hsite s hs,Matrix.mul_smul,hJJ]
  have hWqq : StopProofs.compress Q Q W=(Complex.I*s) • (1:Block f) := by
    rw [StopProofs.compress,Matrix.mul_assoc,hsite (-s) hsneg,Matrix.mul_smul,hQQ]
    simp
  have hWpq : StopProofs.compress J Q W=0 := by
    rw [StopProofs.compress,Matrix.mul_assoc,hsite (-s) hsneg,Matrix.mul_smul,hJQ,smul_zero]
  have hWqp : StopProofs.compress Q J W=0 := by
    rw [StopProofs.compress,Matrix.mul_assoc,hsite s hs,Matrix.mul_smul,hQJ,smul_zero]
  have hgap : (-Complex.I*s)-(Complex.I*s)≠0 := by
    rcases hs with rfl | rfl <;> norm_num [Complex.ext_iff]
  have hlevel : AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℂ => p.1.2) ((0,t),(e:ℂ)) :=
    analyticAt_snd.comp analyticAt_fst
  have hmomentum : AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℂ => p.1.1) ((0,t),(e:ℂ)) :=
    analyticAt_fst.comp analyticAt_fst
  have ha : AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℂ => Real.arccos (p.1.2/4))
      ((0,t),(e:ℂ)) :=
    (StopProofs.arccos_analytic (t/4) (by rw [abs_div]; norm_num; linarith)).comp_of_eq
      (show AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℂ => p.1.2/4) ((0,t),(e:ℂ)) from
        hlevel.div_const) rfl
  have hT : AnalyticAt ℝ T ((0,t),(e:ℂ)) :=
    StopProofs.tickQuotient_joint_analytic f ha ha.div_const hmomentum rfl
  have hk : AnalyticAt ℝ κ ((0,t),(e:ℂ)) :=
    (Complex.ofRealCLM.analyticAt _).comp hmomentum
  obtain ⟨hA,hG⟩ := StopProofs.schurExtension_analytic J Q W T κ ε
    (-Complex.I*s) (Complex.I*s) ((0,t),(e:ℂ)) hT hk analyticAt_snd rfl hQQ hWqq hgap
  have hW (p : (ℝ × ℝ) × ℂ) : W+κ p • T p=tiedTick f p.1.1 p.1.2 :=
    StopProofs.tickQuotient_identity f _ _ _
  have hCT (v : ℝ) (E : ℂ) :
      StopProofs.compress J J (T ((0,v),E))=(1/4:ℂ) •
        Hblock f (Real.arccos (v/4)) (Real.arccos (v/4)/f.q) := by
    change siteCompression f s (StopProofs.tickQuotient f _ _ 0)=_
    rw [StopProofs.tickQuotient_zero,← prop3_tick_derivative]
    exact (prop3_compression f _ _ s hs).2.2
  refine ⟨A,hA,?_,?_,?_⟩
  · intro v E
    change StopProofs.schurExtension J Q W (T ((0,v),E)) (-Complex.I*s) 0 E=_
    rw [StopProofs.schurExtension_zero,hCT]
    norm_num [smul_smul]
  · intro p hp
    have hpC : κ p≠0 := by dsimp [κ]; exact_mod_cast hp
    rw [show A p=(4/κ p) • StopProofs.schur J Q
        ((-Complex.I*s+κ p*ε p/4) • 1-(W+κ p • T p)) from
      StopProofs.schurExtension_eq J Q W (T p) (-Complex.I*s) (κ p) (ε p)
        hpC hJJ hJQ hQJ hWpp hWpq hWqp,hW]
    rfl
  · filter_upwards [hG] with p hp hdet
    have hscaled := StopProofs.schur_scaled_extension J Q W (T p) (-Complex.I*s)
      (κ p) (ε p) hJJ hJQ hQJ hWpp hWpq hWqp
    have hS : (StopProofs.schur J Q
        ((-Complex.I*s+κ p*ε p/4) • 1-(W+κ p • T p))).det=0 := by
      rw [hscaled,Matrix.det_smul,hdet,mul_zero]
    have hM := StopProofs.schur_singular_lift J Q
      ((-Complex.I*s+κ p*ε p/4) • 1-(W+κ p • T p)) hJJ hJQ
      (StopProofs.inclusion_complete f s hs) hp hS
    rw [hW] at hM
    simpa only [Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal] using hM

/-- Tied-wrap form of the simple energy polynomial used by the divided block. -/
theorem prop3_tied_energy_polynomial (f : Flux) (t : ℝ) (ht : |t|<4) :
    (Hblock f (Real.arccos (t/4)) (Real.arccos (t/4)/f.q)).charpoly=
      (P f).map Complex.ofRealHom-Polynomial.C (t:ℂ) := by
  have hq : (f.q:ℝ)≠0 := by exact_mod_cast f.q_pos.ne'
  have hwrap : (f.q:ℝ)*(Real.arccos (t/4)/(f.q:ℝ))=Real.arccos (t/4) := by field_simp
  have ha : -1≤t/4 ∧ t/4≤1 := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  rw [energy_chambers_polynomial,hwrap]
  congr 1
  congr 1
  have hp := phase_pair (Real.arccos (t/4))
  rw [Real.cos_arccos ha.1 ha.2] at hp
  push_cast at hp
  linear_combination 2*hp

/-- A slope-labelled chart at either phase collision at k=0. -/
structure StopChart (f : Flux) (stop : ℂ) (t₀ e₀ : ℝ) where
  z : ℝ × ℝ → ℂ
  energy : ℝ → ℝ
  analytic_z : AnalyticAt ℝ z (0,t₀)
  analytic_energy : AnalyticAt ℝ energy t₀
  initial_energy : energy t₀ = e₀
  level : ∀ᶠ t in 𝓝 t₀, (P f).eval (energy t) = t
  at_stop : ∀ᶠ t in 𝓝 t₀, z (0,t) = stop
  slope : ∀ᶠ t in 𝓝 t₀, HasDerivAt (fun k => z (k,t)) ((energy t : ℂ)/4) 0
  root : ∀ᶠ kt in 𝓝 (0,t₀), (tiedTick f kt.1 kt.2).charpoly.eval (z kt) = 0

/-- Proposition 3.1: the divided Schur block gives a joint analytic energy factor. -/
theorem prop3_resolved_stop_factorization (f : Flux) (t e : ℝ) (ht : |t| < 4)
    (he : (P f).eval e = t) (s : ℂ) (hs : s = Complex.I ∨ s = -Complex.I) :
    ∃ (g : ℝ × ℝ → ℂ) (C : StopChart f s t e), AnalyticAt ℝ g (0,t) ∧
      (∀ kt : ℝ × ℝ, C.z kt=s+(kt.1:ℂ)*g kt/4) ∧ g (0,t)=(e:ℂ) := by
  set_option maxHeartbeats 1600000 in
    let r : ℂ := Complex.I*s
    have hr : r=1 ∨ r= -1 := by rcases hs with rfl | rfl <;> norm_num [r]
    have hphase : -Complex.I*r=s := by
      dsimp [r]
      linear_combination -s*Complex.I_sq
    obtain ⟨A,hA,hAz,hAm,hAr⟩ := prop3_joint_divided_block f r hr t e ht
    let F : (ℝ × ℝ) × ℂ → ℂ := fun p => (A p).det
    have hF : AnalyticAt ℝ F ((0,t),(e:ℂ)) := StopProofs.matrix_det_analytic hA
    have hbase (v : ℝ) (hv : |v|<4) (w : ℂ) :
        F ((0,v),w)=((P f).map Complex.ofRealHom).eval w-(v:ℂ) := by
      change (A ((0,v),w)).det=_
      rw [hAz]
      have h := congrArg (fun p : ℂ[X] => p.eval w) (prop3_tied_energy_polynomial f v hv)
      simpa only [Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,
        Polynomial.eval_sub,Polynomial.eval_C] using h
    have hF0 : F ((0,t),(e:ℂ))=0 := by
      rw [hbase t ht]
      have hm := Polynomial.eval_map_apply (p := P f) Complex.ofRealHom e
      simpa only [Complex.ofRealHom_eq_coe,he,sub_self] using
        congrArg (fun w : ℂ => w-(t:ℂ)) hm
    have hx : t/4 ∈ band := by
      constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
    have he4 : (P f).eval e=4*(t/4) := by rw [he]; ring
    have hsimple : (P f).derivative.eval e≠0 :=
      ((prop1_simple_roots f (t/4) hx).2 e ((mem_levelRoots_iff f (t/4) e).mpr he4)).2
    have hd : HasDerivAt (fun w : ℂ => F ((0,t),w)) (((P f).derivative.eval e:ℝ):ℂ) (e:ℂ) := by
      rw [show (fun w : ℂ => F ((0,t),w))=
          (fun w : ℂ => ((P f).map Complex.ofRealHom).eval w-(t:ℂ)) from funext (hbase t ht)]
      have h := (((P f).map Complex.ofRealHom).hasDerivAt (e:ℂ)).sub_const (t:ℂ)
      have hc : (((P f).map Complex.ofRealHom).derivative).eval (e:ℂ)=
          (((P f).derivative.eval e:ℝ):ℂ) := by
        rw [Polynomial.derivative_map]
        exact Polynomial.eval_map_apply (p := (P f).derivative) Complex.ofRealHom e
      rwa [hc] at h
    obtain ⟨g,hg,hga,hgr,hgu⟩ := StopProofs.analytic_simple_root F (0,t) (e:ℂ)
      (((P f).derivative.eval e:ℝ):ℂ) hF hF0 hd (by exact_mod_cast hsimple)
    obtain ⟨v,hv,hva,hvl⟩ := energy_local_inverse f (t/4) e he4 hsimple
    let energy : ℝ → ℝ := fun u => v (u/4)
    have henergy : energy t=e := hv
    have hea : AnalyticAt ℝ energy t := hva.comp_of_eq
      (show AnalyticAt ℝ (fun u : ℝ => u/4) t from analyticAt_id.div_const) rfl
    have hele : ∀ᶠ u in 𝓝 t, (P f).eval (energy u)=u := by
      have hm : ContinuousAt (fun u : ℝ => u/4) t := continuousAt_id.div_const 4
      filter_upwards [hm.tendsto.eventually hvl] with u hu
      simpa only [energy,mul_div_cancel₀ _ (by norm_num : (4:ℝ)≠0)] using hu
    have hband : ∀ᶠ u : ℝ in 𝓝 t, |u|<4 :=
      (continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds ht
    have hg0 : ∀ᶠ u in 𝓝 t, g (0,u)=(energy u:ℂ) := by
      have hmap : Tendsto (fun u : ℝ => (((0:ℝ),u),(energy u:ℂ))) (𝓝 t)
          (𝓝 (((0:ℝ),t),(e:ℂ))) := by
        have hc : ContinuousAt (fun u : ℝ => (((0:ℝ),u),(energy u:ℂ))) t :=
          (continuousAt_const.prodMk continuousAt_id).prodMk
            (Complex.continuous_ofReal.continuousAt.comp hea.continuousAt)
        simpa only [henergy] using hc.tendsto
      filter_upwards [hmap.eventually hgu,hele,hband] with u hu hle hbu
      apply hu.mp
      rw [hbase u hbu]
      have hm := Polynomial.eval_map_apply (p := P f) Complex.ofRealHom (energy u)
      simpa only [Complex.ofRealHom_eq_coe,hle,sub_self] using
        congrArg (fun w : ℂ => w-(u:ℂ)) hm
    let z : ℝ × ℝ → ℂ := fun kt => s+(kt.1:ℂ)*g kt/4
    have hza : AnalyticAt ℝ z (0,t) :=
      analyticAt_const.add ((((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst).mul hga).div_const)
    have hslope : ∀ᶠ u in 𝓝 t,
        HasDerivAt (fun k => z (k,u)) ((energy u:ℂ)/4) 0 := by
      have hm : Tendsto (fun u : ℝ => ((0:ℝ),u)) (𝓝 t) (𝓝 ((0:ℝ),t)) :=
        (continuousAt_const.prodMk continuousAt_id).tendsto
      filter_upwards [hm.eventually hga.eventually_analyticAt,hg0] with u hu h0
      have hau : AnalyticAt ℝ (fun k : ℝ => g (k,u)) 0 :=
        hu.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
      have h := ((((hasDerivAt_id (0:ℝ)).ofReal_comp).mul hau.differentiableAt.hasDerivAt).div_const 4).const_add s
      simpa only [z,Pi.mul_apply,id_eq,one_mul,Complex.ofReal_zero,Complex.ofReal_one,
        zero_mul,add_zero,h0] using h
    have hroot : ∀ᶠ kt in 𝓝 (0,t), (tiedTick f kt.1 kt.2).charpoly.eval (z kt)=0 := by
      have hm : Tendsto (fun kt : ℝ × ℝ => (kt,g kt)) (𝓝 (0,t)) (𝓝 ((0,t),(e:ℂ))) := by
        simpa only [hg,id_eq] using (continuousAt_id.prodMk hga.continuousAt).tendsto
      filter_upwards [hgr,hm.eventually hAr] with kt hgr hAr
      simpa only [hphase,z] using hAr hgr
    have hstop : ∀ᶠ u in 𝓝 t, z (0,u)=s :=
      Eventually.of_forall (by intro u; simp [z])
    let C : StopChart f s t e := ⟨z,energy,hza,hea,henergy,hele,hstop,hslope,hroot⟩
    exact ⟨g,C,hga,(by intro kt; rfl),hg⟩

theorem prop3_resolved_stop (f : Flux) (t e : ℝ) (ht : |t| < 4)
    (he : (P f).eval e = t) (s : ℂ) (hs : s = Complex.I ∨ s = -Complex.I) :
    Nonempty (StopChart f s t e)  := by
  obtain ⟨g,C,hga,hz,hg⟩ := prop3_resolved_stop_factorization f t e ht he s hs
  exact ⟨C⟩

/-- §3.1, one free site: the tick trace and the full-turn elliptic time. -/
theorem prop3_one_site (f : Flux) (hq : f.q = 1) (k x : ℝ) (hx : x ∈ band) :
    (tiedTick f k (4*x)).trace = 2*x*Real.sin k ∧
      (∫ ψ in (0:ℝ)..2*Real.pi, (delta x ψ)⁻¹) = squarePeriod x := by
  constructor
  · simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using StopProofs.tied_trace f hq k x hx
  · exact StopProofs.one_site_period x hx

theorem prop3_one_site_dispersion (f : Flux) (hq : f.q = 1) (k x : ℝ)
    (hx : x ∈ band) (hk : Real.sin k ≠ 0) (z : ℂ) (hz : z ≠ 0) :
    ((tiedTick f k (4*x)).charpoly.eval z = 0 ↔
      (4*x : ℂ) = r (rapidity k)*(z+z⁻¹)) := by
  rw [StopProofs.one_site_charpoly f hq k x hx, StopProofs.rapidity_r k hk]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
  have hk' : (Real.sin k:ℂ) ≠ 0 := by exact_mod_cast hk
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  constructor <;> intro h
  · field_simp [hz, hk']
    linear_combination -2*h
  · field_simp [hz, hk'] at h
    linear_combination -(1/2:ℂ)*h
/-- §3.1, one free site: the exact eigenphase equation cos θ=x sin k. -/
theorem prop3_one_site_phase (f : Flux) (hq : f.q = 1) (k x θ : ℝ)
    (hx : x ∈ band) :
    ((tiedTick f k (4*x)).charpoly.eval (phase θ) = 0 ↔
      Real.cos θ = x*Real.sin k) := by
  rw [StopProofs.one_site_charpoly f hq k x hx]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one]
  have hp : phase θ ≠ 0 := Complex.exp_ne_zero _
  have hid : (phase θ)^2-(2*x*Real.sin k:ℝ)*phase θ+1 =
      phase θ*(2*(Real.cos θ:ℂ)-(2*x*Real.sin k:ℝ)) := by
    have h := phase_pair θ
    field_simp [hp] at h
    linear_combination h
  rw [hid, mul_eq_zero, or_iff_right hp, sub_eq_zero]
  norm_cast
  constructor <;> intro h <;> linarith
/-- §3.1 and Example 3.3: dk/dτ on the increasing branch,
expressed without choosing an origin for Hamiltonian elapsed time τ. -/
theorem prop3_one_site_speed (f : Flux) (hq : f.q = 1) (k x : ℝ)
    (hx : x ∈ band) (hk : Real.sin k ≠ 0) (z : ℂ)
    (hz : z ∈ tickRoots f k (4*x)) (hp : 0 < elapsedSlope f k z) :
    (elapsedSlope f k z)⁻¹ = delta x k := by
  have hr : (tiedTick f k (4*x)).charpoly.eval z=0 := by
    simpa [tickRoots, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero] using hz
  have hunit := StopProofs.one_site_root_unit f hq k x hx z hr
  rw [StopProofs.one_site_elapsed f hq k hk z hunit] at hp ⊢
  rw [inv_inv]
  have him : 0<z.im := inv_pos.mp hp
  rw [delta, ← (StopProofs.one_site_root_coordinates f hq k x hx z hunit hr).2,
    Real.sqrt_sq him.le]

/-! Facing-end pulse equations, before division by a transmitting entry. -/
def facingPulse (u y : ℂ) : Mat₂ ℂ :=
  (1+u^2)⁻¹ • (!![u, Complex.I; Complex.I, u] *
    !![u, Complex.I*y; Complex.I/y, u])
def PulseEquations (u z y : ℂ) (v next : Fin 2 → ℂ) : Prop :=
  Complex.I*z*v 1 = -Complex.I*(facingPulse u y) 0 0*v 0 +
    (facingPulse u y) 0 1*next 1 ∧
  z*next 0 = -Complex.I*(facingPulse u y) 1 0*v 0 +
    (facingPulse u y) 1 1*next 1
theorem prop6a_pulse_product (u y : ℂ) :
    facingPulse u y = (1+u^2)⁻¹ •
      !![u^2-y⁻¹, Complex.I*u*(1+y); Complex.I*u*(1+y⁻¹), u^2-y] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [facingPulse, pow_two, div_eq_mul_inv] <;>
    ring_nf <;> simp [Complex.I_sq, sub_eq_add_neg]

/-- The facing pulse in physical half-angle coordinates, before elimination. -/
theorem prop6a_running_pulse (k : ℝ) (hk : Real.sin k ≠ 0) (y : ℂ) :
    RowProofs.localPulse k y = facingPulse (rapidity k) y := by
  rw [RowProofs.localPulse_normalized k hk, prop6a_pulse_product]
/-- The undivided local equations in one transverse weighted-shift channel (§5). -/
theorem prop6a_diagonal_equations {f : Flux} {a b : ℝ}
    (C : RowProofs.TransverseFrame f a b) (k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (v : EndVector f) (hv : (tick f a b k).mulVec v = z • v) (n : ℕ) :
    PulseEquations (rapidity k) z (omega f^n*C.Y)
      (RowProofs.channelEnds C v n) (RowProofs.channelEnds C v (n+1)) := by
  simpa only [PulseEquations, ← prop6a_running_pulse k hk] using
    RowProofs.channel_eigen_equations C k z v hv n

theorem prop6a_pulse_equations (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (v : EndVector f) (hv : (tick f a b k).mulVec v = z • v) :
    v ≠ 0 → ∃ (Y : ℂ) (ends : ℕ → Fin 2 → ℂ), Y ≠ 0 ∧
      relativeWrap f Y = phase ((f.q : ℝ)*b)/(phase a) ∧ ends 0 ≠ 0 ∧
      ends f.q = phase a • ends 0 ∧
      ∀ j < f.q, PulseEquations (rapidity k) z (omega f^j*Y) (ends j) (ends (j+1)) := by
  intro hv0
  obtain ⟨C⟩ := RowProofs.exists_transverse_frame f a b
  obtain ⟨m,hm⟩ := RowProofs.exists_initial_channel C v hv0
  let C' := RowProofs.shiftedFrame C m
  exact ⟨C'.Y, RowProofs.channelEnds C' v, RowProofs.frame_Y_ne_zero C',
    RowProofs.frame_wrap C', hm, RowProofs.channel_period C' v,
    fun j _ => prop6a_diagonal_equations C' k hk z v hv j⟩
/-- Elimination into (5.1), including the cleared consequence at y=-1. -/
theorem prop6a_eliminate (f : Flux) (u z Y : ℂ) (j : ℕ)
    (hu : u ≠ 0) (hz : z ≠ 0) (hY : Y ≠ 0) (hden : 1+u^2 ≠ 0)
    (v next : Fin 2 → ℂ) (h : PulseEquations u z (omega f^j*Y) v next) :
    (1+omega f^j*Y) • next = (Frow f u z Y j).mulVec v := by
  let y := omega f^j*Y
  have hy : y ≠ 0 := mul_ne_zero (pow_ne_zero _ (omega_ne_zero f)) hY
  have h₁ := h.1
  have h₂ := h.2
  simp only [prop6a_pulse_product, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.head_fin_const] at h₁ h₂
  change Complex.I*z*v 1 = -Complex.I*((1+u^2)⁻¹*(u^2-y⁻¹))*v 0 +
    ((1+u^2)⁻¹*(Complex.I*u*(1+y)))*next 1 at h₁
  change z*next 0 = -Complex.I*((1+u^2)⁻¹*(Complex.I*u*(1+y⁻¹)))*v 0 +
    ((1+u^2)⁻¹*(u^2-y))*next 1 at h₂
  have he₁ : (1+u^2)*z*v 1 = -(u^2-y⁻¹)*v 0+u*(1+y)*next 1 := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination (norm := (field_simp [hden]; ring)) (1+u^2)*h₁
  have he₂ : (1+u^2)*z*next 0 = u*(1+y⁻¹)*v 0+(u^2-y)*next 1 := by
    linear_combination (norm := (field_simp [hden]; ring_nf; simp [Complex.I_sq]))
      (1+u^2)*h₂
  ext i
  fin_cases i <;>
    simp only [Pi.smul_apply, smul_eq_mul, Frow, rowOver, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · change (1+y)*next 0 = (u+u⁻¹)/z*v 0+(u-y/u)*v 1
    linear_combination (norm := (field_simp [hu, hz, hy, hden]; ring))
      ((1+y)/((1+u^2)*z))*he₂ - ((u^2-y)/((1+u^2)*u*z))*he₁
  · change (1+y)*next 1 = (u-y⁻¹/u)*v 0+(u+u⁻¹)*z*v 1
    linear_combination (norm := (field_simp [hu]; ring)) -(1/u)*he₁
theorem prop6a_transmit (f : Flux) (u z Y : ℂ) (j : ℕ)
    (hu : u ≠ 0) (hz : z ≠ 0) (hY : Y ≠ 0) (hden : 1+u^2 ≠ 0)
    (htrans : 1+omega f^j*Y ≠ 0) (v next : Fin 2 → ℂ) :
    PulseEquations u z (omega f^j*Y) v next ↔
      (1+omega f^j*Y) • next = (Frow f u z Y j).mulVec v := by
  constructor
  · exact prop6a_eliminate f u z Y j hu hz hY hden v next
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    let y := omega f^j*Y
    have hy : y ≠ 0 := mul_ne_zero (pow_ne_zero _ (omega_ne_zero f)) hY
    have htrans' : 1+y ≠ 0 := htrans
    simp only [Pi.smul_apply, smul_eq_mul, Frow, rowOver, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h₀ h₁
    change (1+y)*next 0 = (u+u⁻¹)/z*v 0+(u-y/u)*v 1 at h₀
    change (1+y)*next 1 = (u-y⁻¹/u)*v 0+(u+u⁻¹)*z*v 1 at h₁
    unfold PulseEquations
    simp only [prop6a_pulse_product, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.head_fin_const]
    constructor
    · change Complex.I*z*v 1 = -Complex.I*((1+u^2)⁻¹*(u^2-y⁻¹))*v 0 +
        ((1+u^2)⁻¹*(Complex.I*u*(1+y)))*next 1
      linear_combination (norm := (field_simp [hden, hu, hy]; ring))
        (-Complex.I*u/(1+u^2))*h₁
    · change z*next 0 = -Complex.I*((1+u^2)⁻¹*(Complex.I*u*(1+y⁻¹)))*v 0 +
        ((1+u^2)⁻¹*(u^2-y))*next 1
      linear_combination (norm := (field_simp [hu, hz, hy, hden, htrans']; ring_nf; simp [Complex.I_sq]))
        (z/(1+y))*h₀ - ((u^2-y)/((1+u^2)*(1+y)))*h₁

def endFlip : Mat₂ ℂ := !![0,1;1,0]
theorem prop6a_row_reality (f : Flux) (u z Y : ℂ) (j : ℕ) (hY : ‖Y‖ = 1) :
    endFlip * (Frow f u z Y j).map star * endFlip =
      Frow f (star u) (star z)⁻¹ Y j := by
  have hω : (starRingEnd ℂ) (omega f) = (omega f)⁻¹ :=
    RowProofs.star_eq_inv_of_norm_one _ (RowProofs.omega_norm_one f)
  have hY' : (starRingEnd ℂ) Y = Y⁻¹ := RowProofs.star_eq_inv_of_norm_one _ hY
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [endFlip, Frow, rowOver, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, hω, hY', star_div₀,
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem ordered_involutive_conjugation (A B : ℕ → Mat₂ ℂ) (J : Mat₂ ℂ)
    (hJ : J*J = 1) (hrow : ∀ j, J*A j*J = B j) (n : ℕ) :
    J*ordered A n*J = ordered B n := by
  induction n with
  | zero => simp [ordered, hJ]
  | succ n ih =>
    simp only [ordered]
    calc
      J*(A n*ordered A n)*J = (J*A n*J)*(J*ordered A n*J) := by
        calc
          _ = J*A n*(J*J)*ordered A n*J := by simp [hJ, mul_assoc]
          _ = _ := by simp only [mul_assoc]
      _ = B n*ordered B n := by rw [hrow, ih]
theorem ordered_map_star (A : ℕ → Mat₂ ℂ) (n : ℕ) :
    (ordered A n).map (starRingEnd ℂ) = ordered (fun j => (A j).map (starRingEnd ℂ)) n := by
  induction n with
  | zero => simp [ordered]
  | succ n ih => simp only [ordered, Matrix.map_mul, ih]
theorem endFlip_squared : endFlip*endFlip = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [endFlip, Matrix.mul_apply, Fin.sum_univ_two]
theorem prop6a_transfer_reality (f : Flux) (u z Y : ℂ) (hY : ‖Y‖ = 1) :
    endFlip * (transfer f u z Y).map star * endFlip =
      transfer f (star u) (star z)⁻¹ Y := by
  unfold transfer
  change endFlip * (ordered (Frow f u z Y) f.q).map (starRingEnd ℂ) * endFlip = _
  rw [ordered_map_star]
  exact ordered_involutive_conjugation _ _ endFlip endFlip_squared
    (fun j => prop6a_row_reality f u z Y j hY) f.q

theorem prop6a_independent (f : Flux) (u z Y : ℂ) (hY : Y ≠ 0) :
    (transfer f u z Y).trace = D f u z := by
  exact RowProofs.transfer_trace_constant f u z Y hY

/-- Cycling a row rotates the transverse phase and preserves the trace (§5). -/
theorem prop6a_trace_rotation (f : Flux) (u z Y : ℂ) (hY : Y ≠ 0) :
    (transfer f u z (omega f*Y)).trace = (transfer f u z Y).trace := by
  rw [prop6a_independent f u z _ (mul_ne_zero (omega_ne_zero f) hY),
    prop6a_independent f u z Y hY]

theorem prop6a_trace_reality_symmetry (f : Flux) (u z : ℂ) :
    star (D f u z) = D f (star u) (star z)⁻¹ := by
  have h := congrArg Matrix.trace (prop6a_transfer_reality f u z (-1) (by simp))
  rw [Matrix.trace_mul_cycle, endFlip_squared, Matrix.one_mul] at h
  change star (transfer f u z (-1)).trace = (transfer f (star u) (star z)⁻¹ (-1)).trace
  have ht : star (transfer f u z (-1)).trace = ((transfer f u z (-1)).map star).trace := by
    simp [Matrix.trace, Fin.sum_univ_two]
  exact ht.trans h
theorem prop6a_trace_real (f : Flux) (u : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    (D f u z).im = 0 := by
  have hz' : z*star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hi : (star z)⁻¹ = z := inv_eq_of_mul_eq_one_left hz'
  apply Complex.conj_eq_iff_im.mp
  have h := prop6a_trace_reality_symmetry f (u : ℂ) z
  have hu : star (u : ℂ) = (u : ℂ) := by simp
  rw [hu, hi] at h
  exact h

/-- The determinant of each cleared row in (5.1). -/
theorem prop6a_row_determinant (f : Flux) (u z Y : ℂ) (j : ℕ)
    (hu : u ≠ 0) (hz : z ≠ 0) (hY : Y ≠ 0) :
    (Frow f u z Y j).det = (1+omega f^j*Y)*(1+(omega f^j*Y)⁻¹) :=
  RowProofs.row_det f u z Y j hu hz hY

/-- The forward denominators around one period multiply to 1+Ξ. -/
theorem prop6a_denominators (f : Flux) (Y : ℂ) :
    (∏ j ∈ Finset.range f.q, (1+omega f^j*Y)) = 1+relativeWrap f Y :=
  RowProofs.full_denominators f Y

theorem prop6a_determinant (f : Flux) (u z Y : ℂ)
    (hu : u ≠ 0) (hz : z ≠ 0) (hY : Y ≠ 0) :
    (transfer f u z Y).det = (1+relativeWrap f Y)*(1+(relativeWrap f Y)⁻¹) := by
  simp only [transfer, RowProofs.ordered_det,
    prop6a_row_determinant f u z Y _ hu hz hY, Finset.prod_mul_distrib,
    prop6a_denominators, RowProofs.inverse_denominators]

/-- The physical end pair propagates through the cleared rows, including at a cancelled bond. -/
theorem prop6a_channel_recurrence {f : Flux} {a b : ℝ}
    (C : RowProofs.TransverseFrame f a b) (k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (v : EndVector f)
    (hv : (tick f a b k).mulVec v=z • v) (n : ℕ) :
    (1+omega f^n*C.Y) • RowProofs.channelEnds C v (n+1) =
      (Frow f (rapidity k) z C.Y n).mulVec (RowProofs.channelEnds C v n) := by
  exact prop6a_eliminate f _ z C.Y n (RowProofs.rapidity_controls k hk).1 hz
    (RowProofs.frame_Y_ne_zero C) (RowProofs.rapidity_controls k hk).2.2.1 _ _
    (prop6a_diagonal_equations C k hk z v hv n)

/-- The east wrap becomes the forward multiplier after clearing a period's denominators. -/
theorem prop6a_channel_multiplier {f : Flux} {a b : ℝ}
    (C : RowProofs.TransverseFrame f a b) (k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (v : EndVector f)
    (hv : (tick f a b k).mulVec v=z • v) :
    (transfer f (rapidity k) z C.Y).mulVec (RowProofs.channelEnds C v 0) =
      ((1+relativeWrap f C.Y)*phase a) • RowProofs.channelEnds C v 0 := by
  have h := RowProofs.cleared_ordered_action (Frow f (rapidity k) z C.Y)
    (fun j => 1+omega f^j*C.Y) (RowProofs.channelEnds C v) f.q
    (fun n _ => prop6a_channel_recurrence C k hk z hz v hv n)
  rw [prop6a_denominators,RowProofs.channel_period,smul_smul] at h
  exact h.symm

/-- Away from the cancelled wrap every transmitting denominator is nonzero. -/
theorem prop6a_channel_denominators {f : Flux} {a b : ℝ}
    (C : RowProofs.TransverseFrame f a b)
    (hsum : phase a+phase ((f.q:ℝ)*b) ≠ 0) :
    ∀ j < f.q, 1+omega f^j*C.Y ≠ 0 := by
  have hwhole : 1+relativeWrap f C.Y ≠ 0 := by
    rw [RowProofs.frame_wrap]
    intro h
    apply hsum
    have hp : phase a ≠ 0 := Complex.exp_ne_zero _
    field_simp at h
    linear_combination h
  have hp : (∏ j ∈ Finset.range f.q, (1+omega f^j*C.Y)) ≠ 0 := by
    rwa [prop6a_denominators]
  intro j hj
  exact Finset.prod_ne_zero_iff.mp hp j (Finset.mem_range.mpr hj)

/-- Transmitting rows inject the physical eigenspace into its initial pair (§5). -/
theorem prop6a_channel_injective {f : Flux} {a b : ℝ}
    (C : RowProofs.TransverseFrame f a b) (k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (hsum : phase a+phase ((f.q:ℝ)*b) ≠ 0)
    (v : EndVector f) (hv : (tick f a b k).mulVec v=z • v)
    (h0 : RowProofs.channelEnds C v 0=0) : v=0 := by
  apply RowProofs.channel_separates C v
  have h := RowProofs.recurrence_zero (Frow f (rapidity k) z C.Y)
    (fun j => 1+omega f^j*C.Y) (RowProofs.channelEnds C v) f.q
    (prop6a_channel_denominators C hsum)
    (fun n _ => prop6a_channel_recurrence C k hk z hz v hv n) h0
  exact fun n hn => h n hn.le

/-- The trace at an actual physical root, derived from the forward eigenline and determinant. -/
theorem prop6a_forward_trace (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (hsum : phase a+phase ((f.q:ℝ)*b) ≠ 0)
    (hroot : (tick f a b k).charpoly.eval z=0) :
    D f (rapidity k) z=phase a+(phase a)⁻¹+
      phase ((f.q:ℝ)*b)+(phase ((f.q:ℝ)*b))⁻¹ := by
  obtain ⟨C⟩ := RowProofs.exists_transverse_frame f a b
  obtain ⟨v,hv,hn⟩ := RowProofs.normalized_eigenvector (tick f a b k) z hroot
  have hv0 : v ≠ 0 := by intro h; simp [h] at hn
  have h0 : RowProofs.channelEnds C v 0 ≠ 0 :=
    fun h => hv0 (prop6a_channel_injective C k hk z hz hsum v hv h)
  let α := (1+relativeWrap f C.Y)*phase a
  let β := (1+(relativeWrap f C.Y)⁻¹)*(phase a)⁻¹
  have ha : phase a ≠ 0 := Complex.exp_ne_zero _
  have hb : phase ((f.q:ℝ)*b) ≠ 0 := Complex.exp_ne_zero _
  have hα : α=phase a+phase ((f.q:ℝ)*b) := by
    dsimp [α]
    rw [RowProofs.frame_wrap]
    field_simp
  have hβ : β=(phase a)⁻¹+(phase ((f.q:ℝ)*b))⁻¹ := by
    dsimp [β]
    rw [RowProofs.frame_wrap]
    field_simp
  have hd : (transfer f (rapidity k) z C.Y).det=α*β := by
    rw [prop6a_determinant f _ z C.Y (RowProofs.rapidity_controls k hk).1 hz
      (RowProofs.frame_Y_ne_zero C)]
    dsimp [α,β]
    field_simp
  have ht := RowProofs.matrix2_trace_of_eigen (transfer f (rapidity k) z C.Y) α β
    (hα ▸ hsum) _ h0 (prop6a_channel_multiplier C k hk z hz v hv) hd
  rw [prop6a_independent f _ z C.Y (RowProofs.frame_Y_ne_zero C),hα,hβ] at ht
  linear_combination ht

/-- Distinct physical multipliers give a one dimensional tick eigenspace by transmission. -/
theorem prop6a_physical_eigenline (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (hsum : phase a+phase ((f.q:ℝ)*b) ≠ 0)
    (hprod : phase a*phase ((f.q:ℝ)*b) ≠ 1)
    (hroot : (tick f a b k).charpoly.eval z=0) :
    Module.finrank ℂ (Module.End.eigenspace (tick f a b k).toLin' z) ≤ 1 := by
  obtain ⟨C⟩ := RowProofs.exists_transverse_frame f a b
  let M := transfer f (rapidity k) z C.Y
  let α := (1+relativeWrap f C.Y)*phase a
  let β := (1+(relativeWrap f C.Y)⁻¹)*(phase a)⁻¹
  have ha : phase a ≠ 0 := Complex.exp_ne_zero _
  have hb : phase ((f.q:ℝ)*b) ≠ 0 := Complex.exp_ne_zero _
  have hab := RowProofs.physical_multiplier_algebra (phase a) (phase ((f.q:ℝ)*b)) ha hb
  have hα : α=phase a+phase ((f.q:ℝ)*b) := by
    simpa only [α,RowProofs.frame_wrap] using hab.1
  have hβ : β=(phase a)⁻¹+(phase ((f.q:ℝ)*b))⁻¹ := by
    simpa only [β,RowProofs.frame_wrap] using hab.2
  have htr : M.trace=α+β := by
    dsimp [M]
    rw [prop6a_independent f _ z C.Y (RowProofs.frame_Y_ne_zero C),
      prop6a_forward_trace f a b k hk z hz hsum hroot,hα,hβ]
    ring
  have hdet : M.det=α*β := by
    dsimp [M]
    rw [prop6a_determinant f _ z C.Y (RowProofs.rapidity_controls k hk).1 hz
      (RowProofs.frame_Y_ne_zero C)]
    dsimp [α,β]
    field_simp
  have hαβ : α ≠ β := by
    rw [hα,hβ]
    exact RowProofs.physical_multipliers_distinct _ _ ha hb hsum hprod
  let V := Module.End.eigenspace (tick f a b k).toLin' z
  let W := Module.End.eigenspace M.toLin' α
  let L : V →ₗ[ℂ] W :=
    { toFun := fun v => ⟨RowProofs.initialChannel C v,
        Module.End.mem_eigenspace_iff.mpr
          (prop6a_channel_multiplier C k hk z hz v (Module.End.mem_eigenspace_iff.mp v.property))⟩
      map_add' := by intro v w; apply Subtype.ext; exact (RowProofs.initialChannel C).map_add _ _
      map_smul' := by intro c v; apply Subtype.ext; exact (RowProofs.initialChannel C).map_smul c v }
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply Subtype.ext
    exact prop6a_channel_injective C k hk z hz hsum v
      (Module.End.mem_eigenspace_iff.mp v.property) (congrArg Subtype.val hv)
  exact (LinearMap.finrank_le_finrank_of_injective hL).trans
    (RowProofs.matrix2_eigenspace_le_one M α β hαβ htr hdet)

/-- Unitarity removes generalized eigenvectors; all roots are simple off the two exceptional wraps. -/
theorem prop6a_generic_simple (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (hsum : phase a+phase ((f.q:ℝ)*b) ≠ 0)
    (hprod : phase a*phase ((f.q:ℝ)*b) ≠ 1) :
    (tick f a b k).charpoly.roots.toFinset.card=2*f.q ∧
      ∀ z, (tick f a b k).charpoly.eval z=0 →
        ‖z‖=1 ∧ (tick f a b k).charpoly.rootMultiplicity z ≤ 1 := by
  have hunitary : (tick f a b k).conjTranspose*tick f a b k=1 := by
    apply RowProofs.product_unitary
    · exact RowProofs.product_unitary _ _
        (RowProofs.pulse_unitary f _ (RowProofs.physical_u_unitary f a) k)
        (RowProofs.pulse_unitary f _ (RowProofs.physical_v_unitary f b) k)
    · simp only [Matrix.conjTranspose_smul,RowProofs.swap_hermitian,star_neg,
        Complex.star_def,Complex.conj_I,neg_neg,Matrix.smul_mul,Matrix.mul_smul,
        smul_smul,RowProofs.swap_square f 1 (by simp)]
      simp [Complex.I_sq]
  have hm (z : ℂ) (hroot : (tick f a b k).charpoly.eval z=0) :
      ‖z‖=1 ∧ (tick f a b k).charpoly.rootMultiplicity z ≤ 1 := by
    have hn := RowProofs.unitary_root_norm _ hunitary z hroot
    have hz : z ≠ 0 := by intro h; simp [h] at hn
    exact ⟨hn,RowProofs.unitary_rootMultiplicity_le_one _ hunitary z hroot
      (prop6a_physical_eigenline f a b k hk z hz hsum hprod hroot)⟩
  refine ⟨?_,hm⟩
  rw [RowProofs.root_count_of_multiplicity (Matrix.charpoly_monic _).ne_zero
    (fun z hz => (hm z hz).2),Matrix.charpoly_natDegree_eq_dim]
  simp

/-- The extreme stays give degree 2q and leading coefficient one after normalization (§5). -/
theorem prop6a_extreme_stays (f : Flux) (k : ℝ) (hk : Real.sin k ≠ 0) (level : ℂ) :
    (RowProofs.chambersPolynomial f (rapidity k) level).Monic ∧
      (RowProofs.chambersPolynomial f (rapidity k) level).natDegree=2*f.q := by
  exact RowProofs.chambersPolynomial_monic f (rapidity k) level
    (RowProofs.rapidity_controls k hk).2.1

/-- The extreme stays fix the monic polynomial once its physical roots are known. -/
theorem prop6a_generic_chambers (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (hsum : phase a+phase ((f.q:ℝ)*b) ≠ 0)
    (hprod : phase a*phase ((f.q:ℝ)*b) ≠ 1) :
    (tick f a b k).charpoly=RowProofs.chambersPolynomial f (rapidity k)
      (phase a+(phase a)⁻¹+phase ((f.q:ℝ)*b)+(phase ((f.q:ℝ)*b))⁻¹) := by
  let P := (tick f a b k).charpoly
  let level := phase a+(phase a)⁻¹+phase ((f.q:ℝ)*b)+(phase ((f.q:ℝ)*b))⁻¹
  have hs := prop6a_generic_simple f a b k hk hsum hprod
  let e : Fin (2*f.q) ≃ ↥P.roots.toFinset := Fintype.equivOfCardEq (by simpa [P] using hs.1.symm)
  let roots : Fin (2*f.q) → ℂ := fun i => (e i).val
  have hinj : Function.Injective roots := fun i j h => e.injective (Subtype.ext h)
  have hroot (i : Fin (2*f.q)) : P.eval (roots i)=0 := by
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp
      (Multiset.mem_toFinset.mp (e i).property)
  have hQ := prop6a_extreme_stays f k hk level
  apply AubryAndre.Fibre.monic_eq_of_common_roots (2*f.q) P _
    (Matrix.charpoly_monic _) hQ.1 (by simp [P]) hQ.2 roots hinj hroot
  intro i
  have hn := (hs.2 (roots i) (hroot i)).1
  have hz : roots i ≠ 0 := by intro h; simp [h] at hn
  rw [RowProofs.chambersPolynomial_eval f _ level _ hz]
  have ht := prop6a_forward_trace f a b k hk (roots i) hz hsum (hroot i)
  simp only [level] at *
  rw [ht,sub_self,mul_zero]

theorem prop6a_chambers (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : z ≠ 0) :
    (tick f a b k).charpoly.eval z = (z / r (rapidity k))^f.q *
      (D f (rapidity k) z - phase a - (phase a)⁻¹ -
        phase ((f.q : ℝ)*b) - (phase ((f.q : ℝ)*b))⁻¹) := by
  have hevent : (fun x => (tick f x b k).charpoly.eval z) =ᶠ[𝓝[≠] a]
      (fun x => (z/r (rapidity k))^f.q*(D f (rapidity k) z-
        (phase x+(phase x)⁻¹+phase ((f.q:ℝ)*b)+(phase ((f.q:ℝ)*b))⁻¹))) := by
    filter_upwards [RowProofs.phase_eventually_ne a (-phase ((f.q:ℝ)*b)),
      RowProofs.phase_eventually_ne a ((phase ((f.q:ℝ)*b))⁻¹)] with x hx hy
    have hsum : phase x+phase ((f.q:ℝ)*b) ≠ 0 := by
      intro h
      apply hx
      linear_combination h
    have hprod : phase x*phase ((f.q:ℝ)*b) ≠ 1 := by
      intro h
      apply hy
      apply mul_right_cancel₀ (Complex.exp_ne_zero _ : phase ((f.q:ℝ)*b) ≠ 0)
      change phase x*phase ((f.q:ℝ)*b)=(phase ((f.q:ℝ)*b))⁻¹*phase ((f.q:ℝ)*b)
      rw [h]
      exact (inv_mul_cancel₀ (Complex.exp_ne_zero _ : phase ((f.q:ℝ)*b) ≠ 0)).symm
    rw [prop6a_generic_chambers f x b k hk hsum hprod,
      RowProofs.chambersPolynomial_eval f _ _ z hz]
  have hL := (RowProofs.tick_charpoly_eval_continuous f b k z).continuousAt.tendsto
    |>.mono_left (show 𝓝[≠] a ≤ 𝓝 a from nhdsWithin_le_nhds)
  have hRc : Continuous (fun x : ℝ => (z/r (rapidity k))^f.q*(D f (rapidity k) z-
      (phase x+(phase x)⁻¹+phase ((f.q:ℝ)*b)+(phase ((f.q:ℝ)*b))⁻¹))) :=
    continuous_const.mul (continuous_const.sub (RowProofs.physical_level_continuous f b))
  have hR := hRc.continuousAt.tendsto
    |>.mono_left (show 𝓝[≠] a ≤ 𝓝 a from nhdsWithin_le_nhds)
  have heq := tendsto_nhds_unique (hL.congr' hevent) hR
  convert heq using 1 <;> ring

theorem prop6a_physical_trace (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z Y : ℂ) (hz : z ≠ 0) (hY : Y ≠ 0)
    (hwrap : relativeWrap f Y = phase ((f.q : ℝ)*b)/phase a)
    (hroot : (tick f a b k).charpoly.eval z = 0) :
    (transfer f (rapidity k) z Y).trace =
      (1+relativeWrap f Y)*phase a + (1+(relativeWrap f Y)⁻¹)*(phase a)⁻¹ := by
  rw [prop6a_chambers f a b k hk z hz] at hroot
  have hc : (z/r (rapidity k))^f.q ≠ 0 :=
    pow_ne_zero _ (div_ne_zero hz (RowProofs.rapidity_controls k hk).2.1)
  have hl := (mul_eq_zero.mp hroot).resolve_left hc
  rw [prop6a_independent f _ _ Y hY, hwrap]
  have hp : phase a ≠ 0 := Complex.exp_ne_zero _
  have hb : phase ((f.q:ℝ)*b) ≠ 0 := Complex.exp_ne_zero _
  have hD : D f (rapidity k) z = phase a + (phase a)⁻¹ +
      phase ((f.q:ℝ)*b) + (phase ((f.q:ℝ)*b))⁻¹ := by
    linear_combination hl
  rw [hD]
  field_simp
  <;> ring
theorem matrix2_multipliers (A : Mat₂ ℂ) (α β : ℂ)
    (htr : A.trace = α+β) (hdet : A.det = α*β) :
    A.charpoly = (Polynomial.X-Polynomial.C α)*(Polynomial.X-Polynomial.C β) := by
  rw [Matrix.charpoly_fin_two, htr, hdet]
  simp only [map_add, map_mul]
  ring

/-- The two actual monodromy multipliers, with the forward denominators cleared. -/
theorem prop6a_physical_multipliers (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z Y : ℂ) (hz : z ≠ 0) (hY : Y ≠ 0)
    (hwrap : relativeWrap f Y = phase ((f.q : ℝ)*b)/phase a)
    (hroot : (tick f a b k).charpoly.eval z = 0) :
    (transfer f (rapidity k) z Y).charpoly =
      (Polynomial.X - Polynomial.C ((1+relativeWrap f Y)*phase a)) *
      (Polynomial.X - Polynomial.C ((1+(relativeWrap f Y)⁻¹)*(phase a)⁻¹)) := by
  apply matrix2_multipliers
  · exact prop6a_physical_trace f a b k hk z Y hz hY hwrap hroot
  · rw [prop6a_determinant f _ z Y (by
      have hk' : Real.sin (k/2) ≠ 0 := by
        intro h
        apply hk
        rw [show k = k/2+k/2 by ring, Real.sin_add, h]
        ring
      have hc : Real.cos (k/2) ≠ 0 := by
        intro h
        apply hk
        rw [show k = k/2+k/2 by ring, Real.sin_add, h]
        ring
      have hu : rapidity k ≠ 0 := div_ne_zero hc hk'
      exact_mod_cast hu) hz hY]
    have hp : phase a ≠ 0 := Complex.exp_ne_zero _
    calc
      _ = ((1+relativeWrap f Y)*(1+(relativeWrap f Y)⁻¹))*(phase a*(phase a)⁻¹) := by
        rw [mul_inv_cancel₀ hp, mul_one]
      _ = _ := by ring

/-- At a physical root the derivative of Chambers' prefactor drops out. -/
theorem prop6a_chambers_derivative (f : Flux) (a b k : ℝ) (hk : Real.sin k ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (hroot : (tick f a b k).charpoly.eval z=0) :
    (tick f a b k).charpoly.derivative.eval z=
      (z/r (rapidity k))^f.q*deriv (D f (rapidity k)) z := by
  let level := phase a+(phase a)⁻¹+phase ((f.q:ℝ)*b)+(phase ((f.q:ℝ)*b))⁻¹
  have he : (fun w => (tick f a b k).charpoly.eval w) =ᶠ[𝓝 z]
      (fun w => (w/r (rapidity k))^f.q*(D f (rapidity k) w-level)) := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    rw [prop6a_chambers f a b k hk w hw]
    dsimp [level]
    ring
  have hzero : D f (rapidity k) z-level=0 := by
    have h := he.eq_of_nhds
    rw [hroot] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (pow_ne_zero _ (div_ne_zero hz (RowProofs.rapidity_controls k hk).2.1))
  have hd := (((hasDerivAt_id z).div_const (r (rapidity k))).pow f.q).mul
    ((RowProofs.D_analytic f (rapidity k) z hz).differentiableAt.hasDerivAt.sub_const level)
  have hh := (hd.congr_of_eventuallyEq he).deriv
  rw [Polynomial.deriv] at hh
  simpa only [hzero,mul_zero,zero_add,Pi.pow_apply,id_eq] using hh

theorem prop6a_simple (f : Flux) (k t : ℝ) (hk : Real.sin k ≠ 0) (ht : |t| < 4) :
    (tickRoots f k t).card = 2*f.q ∧ ∀ z ∈ tickRoots f k t,
      ‖z‖ = 1 ∧ D f (rapidity k) z = t ∧ Dtheta f (rapidity k) z ≠ 0 := by
  let a := Real.arccos (t/4)
  let b := a/(f.q:ℝ)
  have hc := RowProofs.tied_wrap_controls f t ht
  have hs := prop6a_generic_simple f a b k hk hc.2.1 hc.2.2.1
  refine ⟨hs.1,?_⟩
  intro z hz
  have hroot : (tick f a b k).charpoly.eval z=0 := by
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp
      (Multiset.mem_toFinset.mp hz)
  have hn := (hs.2 z hroot).1
  have hzn : z ≠ 0 := by intro h; simp [h] at hn
  have htrace := prop6a_forward_trace f a b k hk z hzn hc.2.1 hroot
  have hD : D f (rapidity k) z=(t:ℂ) := htrace.trans hc.2.2.2
  refine ⟨hn,hD,?_⟩
  have hpd : (tick f a b k).charpoly.derivative.eval z ≠ 0 := by
    intro hd
    have hm := (Polynomial.one_lt_rootMultiplicity_iff_isRoot
      (Matrix.charpoly_monic (tick f a b k)).ne_zero).mpr ⟨hroot,hd⟩
    have hb := (hs.2 z hroot).2
    omega
  intro hdtheta
  have hdz : deriv (D f (rapidity k)) z=0 := by
    exact (mul_eq_zero.mp hdtheta).resolve_left (mul_ne_zero Complex.I_ne_zero hzn)
  apply hpd
  rw [prop6a_chambers_derivative f a b k hk z hzn hroot,hdz,mul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Proposition 3.1: level differentiation of the joint analytic
Schur branch gives the first-order phase derivative, including E=0. -/
theorem prop3_stop_phase_derivative (f : Flux) (t e : ℝ) (ht : |t|<4)
    (he : (P f).eval e=t) (s : ℂ) (hs : s=Complex.I ∨ s= -Complex.I)
    (C : StopChart f s t e) :
    Tendsto (fun k : ℝ => (k:ℂ)⁻¹*(1/Dtheta f (rapidity k) (C.z (k,t))))
      (𝓝[≠] (0:ℝ)) (𝓝 ((4*Complex.I*s*((P f).derivative.eval e:ℝ))⁻¹)) := by
  let H := WalkSteps.directionalPartial C.z (0,1)
  have hs0 : s≠0 := by rcases hs with rfl | rfl <;> simp
  have hPe : HasDerivAt (fun v : ℝ => (P f).eval v) ((P f).derivative.eval e) (C.energy t) := by
    rw [C.initial_energy]
    exact (P f).hasDerivAt e
  have henergy := hPe.comp t C.analytic_energy.differentiableAt.hasDerivAt
  have hlevel : (fun v => (P f).eval (C.energy v)) =ᶠ[𝓝 t] id := C.level
  have hEd : (P f).derivative.eval e*deriv C.energy t=1 :=
    (henergy.congr_of_eventuallyEq hlevel.symm).unique (hasDerivAt_id t)
  have hd : (P f).derivative.eval e≠0 := by intro h; simp [h] at hEd
  have hEd' : deriv C.energy t=1/(P f).derivative.eval e := by
    apply (eq_div_iff hd).mpr
    simpa only [mul_comm] using hEd
  have hH := WalkSteps.joint_level_slope C.z C.energy t s
    C.analytic_z C.analytic_energy C.at_stop C.slope
  have hZ : Tendsto (fun k : ℝ => Complex.I*C.z (k,t)) (𝓝[≠] (0:ℝ)) (𝓝 (Complex.I*s)) := by
    have hz : ContinuousAt (fun k : ℝ => C.z (k,t)) 0 :=
      C.analytic_z.continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
    have hz' : Tendsto (fun k : ℝ => C.z (k,t)) (𝓝[≠] (0:ℝ)) (𝓝 s) := by
      simpa only [C.at_stop.self_of_nhds] using hz.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.mul hz'
  have hl := hH.div hZ (mul_ne_zero Complex.I_ne_zero hs0)
  have hv : (((deriv C.energy t:ℝ):ℂ)/4)/(Complex.I*s)=
      (4*Complex.I*s*((P f).derivative.eval e:ℝ))⁻¹ := by
    rw [hEd']
    push_cast
    field_simp [Complex.I_ne_zero,hs0,Complex.ofReal_ne_zero.mpr hd]
  rw [hv] at hl
  -- Proposition 3.1: analyticity upgrades the computed coefficient to
  -- the printed phase expansion ∂tθ = k/(4 i s P'(E)) + O(k²).
  let A : ℝ → ℂ := fun k => H (k,t)/(Complex.I*C.z (k,t))
  have hHa : AnalyticAt ℝ (fun k : ℝ => H (k,t)) 0 :=
    (WalkSteps.partial_analytic C.z (0,1) (0,t) C.analytic_z).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl
  have hZa : AnalyticAt ℝ (fun k : ℝ => C.z (k,t)) 0 :=
    C.analytic_z.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hAa : AnalyticAt ℝ A 0 := hHa.div (analyticAt_const.mul hZa)
    (by simpa only [Pi.mul_apply,C.at_stop.self_of_nhds] using mul_ne_zero Complex.I_ne_zero hs0)
  have hHt : HasDerivAt (fun v => C.z (0,v)) (H (0,t)) t := by
    simpa only [H,WalkSteps.directionalPartial,Function.comp_def] using
      C.analytic_z.differentiableAt.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t))
  have hstop : (fun v => C.z (0,v)) =ᶠ[𝓝 t] (fun _ => s) := C.at_stop
  have hH0 : H (0,t)=0 :=
    (hHt.congr_of_eventuallyEq hstop.symm).unique (hasDerivAt_const t s)
  have hA0 : A 0=0 := by simp only [A,hH0,zero_div]
  have hAlim : Tendsto (fun k : ℝ => (k:ℂ)⁻¹*A k) (𝓝[≠] (0:ℝ))
      (𝓝 ((4*Complex.I*s*((P f).derivative.eval e:ℝ))⁻¹)) := by
    convert hl using 1
    funext k
    dsimp only [A,H,Pi.div_apply]
    ring
  have hTaylor := WalkSteps.analytic_remainder_of_scaled_limit A _ hAa hA0 hAlim
  have hExpansionLimit := WalkSteps.linear_expansion_limit A _ hTaylor
  apply hExpansionLimit.congr'
  have hline : ContinuousAt (fun k : ℝ => (k,t)) 0 := continuousAt_id.prodMk continuousAt_const
  have ha := hline.tendsto.eventually C.analytic_z.eventually_analyticAt
  have hr := hline.tendsto.eventually C.root.eventually_nhds
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds,hr.filter_mono nhdsWithin_le_nhds,
    StopProofs.running_punctured 0] with k ha hr hk
  let Z : ℝ → ℂ := fun v => C.z (k,v)
  have hZa : AnalyticAt ℝ Z t := ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hroot : ∀ᶠ v in 𝓝 t, (tiedTick f k v).charpoly.eval (Z v)=0 :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hr
  have hzmem : Z t∈tickRoots f k t := by
    simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots
      (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hroot.self_of_nhds
  obtain ⟨hn,-,hD⟩ := (prop6a_simple f k t hk ht).2 (Z t) hzmem
  have hz0 : Z t≠0 := by intro h; simp [h] at hn
  have hL : (fun v => D f (rapidity k) (Z v)) =ᶠ[𝓝 t] (fun v => (v:ℂ)) := by
    have hb : ∀ᶠ v in 𝓝 t, |v|<4 :=
      (continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds ht
    filter_upwards [hroot,hb] with v hr hv
    have hm : Z v∈tickRoots f k v := by
      simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots
        (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hr
    exact ((prop6a_simple f k v hk hv).2 (Z v) hm).2.1
  have hder := WalkSteps.local_root_derivative f (rapidity k) Z t hz0 hZa hD hL
  have hpartial : HasDerivAt Z (H (k,t)) t := by
    simpa only [Z,H,WalkSteps.directionalPartial,Function.comp_def] using
      ha.differentiableAt.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t k).prodMk (hasDerivAt_id t))
  have heq := hpartial.unique hder
  have hinv : 1/Dtheta f (rapidity k) (Z t)=H (k,t)/(Complex.I*Z t) := by
    apply (eq_div_iff (mul_ne_zero Complex.I_ne_zero hz0)).mpr
    simpa only [mul_comm,mul_left_comm,mul_assoc] using heq.symm
  change (k:ℂ)⁻¹*(H (k,t)/(Complex.I*Z t))=(k:ℂ)⁻¹*(1/Dtheta f (rapidity k) (Z t))
  rw [hinv]

/-- One of the two phase copies of each simple Harper energy at k=0. -/
theorem prop3_stop_copy (f : Flux) (t e : ℝ) (ht : |t| < 4)
    (he : (P f).eval e = t) (s : ℂ) (hs : s = Complex.I ∨ s = -Complex.I)
    (C : StopChart f s t e) :
    Tendsto (fun k => (2*f.q : ℝ)/|Real.sin k| *
      |phaseSlope f k (C.z (k,t))|) (𝓝[≠] (0 : ℝ)) (𝓝 (rootWeight f e/2)) := by
  have hx : t/4 ∈ band := by
    constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  have he4 : (P f).eval e=4*(t/4) := by rw [he]; ring
  have hsimple : (P f).derivative.eval e≠0 :=
    ((prop1_simple_roots f (t/4) hx).2 e ((mem_levelRoots_iff f (t/4) e).mpr he4)).2
  have hscale := prop3_stop_phase_derivative f t e ht he s hs C
  have hs0 : s≠0 := by rcases hs with rfl | rfl <;> simp
  have hn : (4*Complex.I*s*((P f).derivative.eval e:ℝ):ℂ)≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hs0)
      (Complex.ofReal_ne_zero.mpr hsimple)
  have hgrad := hscale.inv₀ (inv_ne_zero hn)
  simp only [mul_inv, inv_inv, one_div] at hgrad
  exact StopProofs.copy_limit_of_gradient f (fun k => C.z (k,t)) s e hs hsimple hgrad
/-- Proposition 3.1: finite root enumeration and passage to the scan limit.
The two chart and contribution obligations are explicit inputs. -/
theorem prop3_stop_sum_limit (f : Flux) (x : ℝ) (hx : x ∈ band)
    (hcharts : ∀ e : ℝ, (P f).eval e = 4*x → ∀ s : ℂ,
      s = Complex.I ∨ s = -Complex.I → Nonempty (StopChart f s (4*x) e))
    (hcopy : ∀ (e : ℝ) (he : (P f).eval e = 4*x) (s : ℂ)
      (hs : s = Complex.I ∨ s = -Complex.I) (C : StopChart f s (4*x) e),
      Tendsto (fun k => (2*f.q : ℝ)/|Real.sin k| *
        |phaseSlope f k (C.z (k,4*x))|) (𝓝[≠] (0 : ℝ)) (𝓝 (rootWeight f e/2))) :
    Tendsto (fun k => runningR f k (4*x)) (𝓝[≠] (0 : ℝ)) (𝓝 (g f x)) := by
  classical
  let E := {e : ℝ // e ∈ levelRoots f x}
  let ι := Bool × E
  let sign : Bool → ℂ := fun b => if b then Complex.I else -Complex.I
  have hsign : ∀ b, sign b=Complex.I ∨ sign b= -Complex.I := by
    intro b; cases b <;> simp [sign]
  have he : ∀ e : E, (P f).eval e.val=4*x := fun e => (mem_levelRoots_iff f x e.val).mp e.property
  let C : (i : ι) → StopChart f (sign i.1) (4*x) i.2.val :=
    fun i => Classical.choice (hcharts i.2.val (he i.2) (sign i.1) (hsign i.1))
  let z : ι → ℝ → ℂ := fun i k => (C i).z (k,4*x)
  have hzero : ∀ i : ι, z i 0=sign i.1 := fun i => (C i).at_stop.self_of_nhds
  have hd : ∀ i : ι, HasDerivAt (z i) ((i.2.val:ℂ)/4) 0 := by
    intro i
    simpa [z, (C i).initial_energy] using (C i).slope.self_of_nhds
  have hinj : Function.Injective (fun i : ι => (z i 0, (i.2.val:ℂ)/4)) := by
    intro i j hij
    apply Prod.ext
    · have h := congrArg Prod.fst hij
      dsimp at h
      rw [hzero, hzero] at h
      cases i with | mk bi ei =>
        cases j with | mk bj ej =>
          cases bi <;> cases bj <;> first
          | rfl
          | have hh := congrArg Complex.im h
            norm_num [sign] at hh
    · apply Subtype.ext
      have h := congrArg Prod.snd hij
      exact_mod_cast (show (i.2.val:ℂ)=(j.2.val:ℂ) by linear_combination 4*h)
  have hevent := StopProofs.eventually_injective_branches z (fun i => (i.2.val:ℂ)/4) 0 hd hinj
  have hroots : ∀ᶠ k in 𝓝 (0:ℝ), ∀ i : ι,
      (tiedTick f k (4*x)).charpoly.eval (z i k)=0 := by
    apply eventually_all.mpr
    intro i
    have hmap : ContinuousAt (fun k : ℝ => (k,4*x)) 0 := continuousAt_id.prodMk continuousAt_const
    exact hmap.tendsto.eventually (C i).root
  have hc : Fintype.card ι=2*f.q := by
    simp [ι, E, (prop1_simple_roots f x hx).1]
  have henum : ∀ᶠ k in 𝓝[≠] (0:ℝ), tickRoots f k (4*x)=Finset.univ.image (fun i => z i k) := by
    filter_upwards [hevent, hroots.filter_mono nhdsWithin_le_nhds] with k hk hr
    exact StopProofs.polynomial_roots_eq_image _ (Matrix.charpoly_monic _).ne_zero _ hk hr
      (by simp [hc])
  have hlim : Tendsto (fun k => ∑ i : ι, (2*f.q:ℝ)/|Real.sin k| *
        |phaseSlope f k (z i k)|) (𝓝[≠] (0:ℝ))
      (𝓝 (∑ i : ι, rootWeight f i.2.val/2)) := by
    exact tendsto_finset_sum _ (fun i _ => hcopy i.2.val (he i.2) (sign i.1) (hsign i.1) (C i))
  have hsum : (∑ i : ι, rootWeight f i.2.val/2)=g f x := by
    simp [ι, Fintype.sum_prod_type, E, g, Finset.sum_div,
      Finset.sum_coe_sort]
    rw [Finset.sum_attach (levelRoots f x) (fun e : ℝ => rootWeight f e/2), ← Finset.sum_div]
    ring
  rw [hsum] at hlim
  apply hlim.congr'
  filter_upwards [henum, hevent] with k henum hinj
  rw [runningR, henum, Finset.sum_image (by intro i _ j _ h; exact hinj h), Finset.mul_sum]
theorem prop3 (f : Flux) (x : ℝ) (hx : x ∈ band) : R f 0 (4*x) = g f x := by
  have ht : |4*x| < 4 := by rcases hx with ⟨hlo,hhi⟩; rw [abs_lt]; constructor <;> linarith
  have hlim := prop3_stop_sum_limit f x hx
    (fun e he s hs => prop3_resolved_stop f (4*x) e ht he s hs)
    (fun e he s hs C => prop3_stop_copy f (4*x) e ht he s hs C)
  simpa [R, Real.sin_zero] using hlim.limUnder_eq

theorem prop6b_open (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    (O f u z).transpose = O f u z ∧ (O f u z).det = 1 ∧
      D f u z = f.q * r u * S f u z := by
  exact ⟨RowProofs.open_symmetric f u z, RowProofs.open_det f u z hu hz,
    RowProofs.open_trace f u z hu hz⟩

theorem running_controls (k : ℝ) (hk : Real.sin k ≠ 0) :
    (rapidity k : ℂ) ≠ 0 ∧ r (rapidity k) ≠ 0 ∧
      1+(rapidity k : ℂ)^2 ≠ 0 ∧ ‖r (rapidity k)‖ = 2/|Real.sin k| := by
  exact RowProofs.rapidity_controls k hk
theorem drivenEnd_pairing (f : Flux) (v : EndVector f) :
    dotProduct (star (drivenEnd f)) v = v (drivenEndIndex f) := by
  classical
  simp [drivenEnd, Pi.star_single]
/-- A unitary eigenbasis on the actual roots, rather than an arbitrary probability list. -/
structure CutSpectralBasis (f : Flux) (k : ℝ) where
  mode : ℂ → EndVector f
  eigen : ∀ ζ ∈ tickRoots f k 0, (reflectingTick f k).mulVec (mode ζ) = ζ • mode ζ
  orthonormal : ∀ ζ ∈ tickRoots f k 0, ∀ η ∈ tickRoots f k 0,
    dotProduct (star (mode ζ)) (mode η) = if ζ = η then 1 else 0
  complete : ∀ v : EndVector f,
    ∑ ζ ∈ tickRoots f k 0, (dotProduct (star (mode ζ)) v) • mode ζ = v
/-- Extension of a constant running density by the punctured limits defining R. -/
theorem running_constant_at_stop (f : Flux) (t c : ℝ)
    (h : ∀ k, Real.sin k ≠ 0 → R f k t = c) (k : ℝ) (hk : Real.sin k = 0) :
    R f k t = c := by
  rw [R, if_pos hk]
  have he : (fun a => runningR f a t) =ᶠ[𝓝[≠] k] fun _ => c := by
    filter_upwards [RowProofs.sin_ne_at_punctured_stop k hk] with a ha
    simpa [R, ha] using h a ha
  exact (tendsto_const_nhds.congr' he.symm).limUnder_eq
def reciprocityFlip (f : Flux) (Y : ℂ) (j : ℕ) : Mat₂ ℂ :=
  !![0, -reciprocityPhase f * (omega f^j*Y); 1, 0]
theorem prop7_flip_row (f : Flux) (u z Y : ℂ) (j : ℕ)
    (hu : u ≠ 0) (hz : z ≠ 0) (hY : Y ≠ 0) :
    Frow f u⁻¹ (reciprocityPhase f/z) Y j = reciprocityPhase f •
      (reciprocityFlip f Y (j+1) * Frow f u z Y j * (reciprocityFlip f Y j)⁻¹) := by
  have hd : reciprocityPhase f ≠ 0 := Complex.exp_ne_zero _
  have h := StopProofs.row_flip (omega f) (reciprocityPhase f) u z (omega f^j*Y)
    hd hu hz (mul_ne_zero (pow_ne_zero _ (omega_ne_zero f)) hY) (StopProofs.reciprocity_square f)
  simpa [Frow, rowOver, reciprocityFlip, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

/-- Telescoping change of frames for an ordered product; no trace assertion is assumed. -/
theorem ordered_gauge (A G : ℕ → Mat₂ ℂ) (c : ℂ)
    (hG : ∀ j, G j*(G j)⁻¹ = 1 ∧ (G j)⁻¹*G j = 1) (n : ℕ) :
    ordered (fun j => c • (G (j+1)*A j*(G j)⁻¹)) n =
      c^n • (G n*ordered A n*(G 0)⁻¹) := by
  induction n with
  | zero => simp [ordered, (hG 0).1]
  | succ n ih =>
    simp only [ordered, ih, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [show G (n+1)*A n*(G n)⁻¹*(G n*ordered A n*(G 0)⁻¹) =
        G (n+1)*(A n*ordered A n)*(G 0)⁻¹ by
      calc
        _ = G (n+1)*A n*((G n)⁻¹*G n)*ordered A n*(G 0)⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [(hG n).2]; simp [mul_assoc]]
    rw [pow_succ']
    rw [mul_comm (c^n) c]
theorem prop7_flip_controls (f : Flux) (Y : ℂ) (hY : Y ≠ 0) :
    reciprocityPhase f^f.q = -1 ∧ reciprocityFlip f Y f.q = reciprocityFlip f Y 0 ∧
    ∀ j, reciprocityFlip f Y j*(reciprocityFlip f Y j)⁻¹ = 1 ∧
      (reciprocityFlip f Y j)⁻¹*reciprocityFlip f Y j = 1 := by
  refine ⟨StopProofs.reciprocity_power f, ?_, ?_⟩
  · simp [reciprocityFlip, (omega_primitive f).pow_eq_one]
  · intro j
    have hd : reciprocityPhase f ≠ 0 := Complex.exp_ne_zero _
    have hy : omega f^j*Y ≠ 0 := mul_ne_zero (pow_ne_zero _ (omega_ne_zero f)) hY
    have hw : omega f^j≠0 := pow_ne_zero _ (omega_ne_zero f)
    rw [reciprocityFlip, StopProofs.flip_inverse _ _ hd hy]
    constructor <;> ext i l <;> fin_cases i <;> fin_cases l <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hd, hy] <;> field_simp
theorem prop7_flip_transfer (f : Flux) (u z Y : ℂ)
    (hu : u ≠ 0) (hz : z ≠ 0) (hY : Y ≠ 0) :
    transfer f u⁻¹ (reciprocityPhase f/z) Y = reciprocityPhase f^f.q •
      (reciprocityFlip f Y f.q * transfer f u z Y * (reciprocityFlip f Y 0)⁻¹) := by
  have hrow : Frow f u⁻¹ (reciprocityPhase f/z) Y =
      fun j => reciprocityPhase f •
        (reciprocityFlip f Y (j+1)*Frow f u z Y j*(reciprocityFlip f Y j)⁻¹) := by
    funext j
    exact prop7_flip_row f u z Y j hu hz hY
  unfold transfer
  rw [hrow]
  exact ordered_gauge _ _ _ (prop7_flip_controls f Y hY).2.2 f.q
theorem prop7_negate_row (f : Flux) (u z Y : ℂ) (j : ℕ) :
    Frow f (-u) (-z) Y j =
      Matrix.diagonal ![1,-1] * Frow f u z Y j * Matrix.diagonal ![1,-1] := by
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [Frow, rowOver, Matrix.diagonal_mul, Matrix.mul_diagonal] <;> ring
theorem prop7_negate_trace (f : Flux) (u z : ℂ) : D f (-u) (-z) = D f u z := by
  let J : Mat₂ ℂ := Matrix.diagonal ![1,-1]
  have hJ : J*J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.mul_apply, Fin.sum_univ_two]
  have h := congrArg Matrix.trace
    (ordered_involutive_conjugation (Frow f u z (-1)) (Frow f (-u) (-z) (-1)) J hJ
      (fun j => (prop7_negate_row f u z (-1) j).symm) f.q)
  rw [Matrix.trace_mul_cycle, hJ, Matrix.one_mul] at h
  exact h.symm

theorem prop7_reciprocity (f : Flux) (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    D f u⁻¹ (reciprocityPhase f / z) = -D f u z ∧ D f (-u) (-z) = D f u z := by
  refine ⟨?_,prop7_negate_trace f u z⟩
  obtain ⟨hc,hperiod,hinv⟩ := prop7_flip_controls f (-1) (by norm_num)
  have h := congrArg Matrix.trace (prop7_flip_transfer f u z (-1) hu hz (by norm_num))
  rw [hc, hperiod, Matrix.trace_smul, Matrix.trace_mul_cycle, (hinv 0).2, Matrix.one_mul] at h
  simpa [D] using h

/-- The q increasing branches, resolved by energy slopes at both stops.
The momentum is lifted to ℝ, so a full turn can permute the branches. -/
structure IncreasingBranches (f : Flux) (t : ℝ) where
  z : Fin f.q → ℝ → ℂ
  speed : Fin f.q → ℝ → ℝ
  analytic_z : ∀ j k, AnalyticAt ℝ (z j) k
  analytic_speed : ∀ j k, AnalyticAt ℝ (speed j) k
  root : ∀ j k, (tiedTick f k t).charpoly.eval (z j k) = 0
  unit : ∀ j k, ‖z j k‖ = 1
  positive : ∀ j k, 0 < speed j k
  running_speed : ∀ j k, Real.sin k ≠ 0 → speed j k = elapsedSlope f k (z j k)
  distinct : ∀ k, Real.sin k ≠ 0 → Function.Injective (fun j => z j k)
  exhaustive : ∀ k, Real.sin k ≠ 0 → ∀ ζ ∈ tickRoots f k t,
    0 < elapsedSlope f k ζ ↔ ∃ j, ζ = z j k
  zero_stop : ∀ j, ∃ e : ℝ, (P f).eval e = t ∧
    (z j 0 = Complex.I ∨ z j 0 = -Complex.I) ∧
    HasDerivAt (z j) ((e : ℂ)/4) 0 ∧ speed j 0 = rootWeight f e
  pi_stop : ∀ j, ∃ e : ℝ, (P f).eval e = -t ∧ speed j Real.pi = rootWeight f e
  density : ∀ k, R f k t = ∑ j, speed j k
  monodromy : Equiv.Perm (Fin f.q)
  turn_z : ∀ j k, z j (k+2*Real.pi) = z (monodromy j) k
  turn_speed : ∀ j k, speed j (k+2*Real.pi) = speed (monodromy j) k

/-- Proposition 5.1's tick determinant at the tied physical scan, used in the local branch construction. -/
theorem prop7_tied_tick_polynomial (f : Flux) (k t : ℝ) (hk : Real.sin k≠0)
    (ht : |t|<4) (z : ℂ) (hz : z≠0) :
    (tiedTick f k t).charpoly.eval z=
      (z/r (rapidity k))^f.q*(D f (rapidity k) z-(t:ℂ)) := by
  have hq : (f.q:ℝ)≠0 := by exact_mod_cast f.q_pos.ne'
  have ha : -1≤t/4 ∧ t/4≤1 := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  have hwrap : (f.q:ℝ)*(Real.arccos (t/4)/(f.q:ℝ))=Real.arccos (t/4) := by field_simp
  rw [tiedTick,prop6a_chambers f _ _ k hk z hz,hwrap]
  have hp := phase_pair (Real.arccos (t/4))
  rw [Real.cos_arccos ha.1 ha.2] at hp
  congr 1
  push_cast at hp
  linear_combination -2*hp

/-- A simple running tick root gives a unique joint analytic clock chart in §5. -/
theorem prop7_running_clock_chart (f : Flux) (k t : ℝ) (hk : Real.sin k≠0)
    (ht : |t|<4) (z₀ : ℂ) (hz₀ : z₀∈tickRoots f k t) :
    ∃ C : StopProofs.LocalClockChart f k t z₀ (elapsedSlope f k z₀),
      ∀ᶠ p : (ℝ × ℝ) × ℂ in 𝓝 ((k,t),z₀),
        (tiedTick f p.1.1 p.1.2).charpoly.eval p.2=0 → C.z p.1=p.2 := by
  obtain ⟨hnorm,hlevel,hgrad⟩ := (prop6a_simple f k t hk ht).2 z₀ hz₀
  have hz0 : z₀≠0 := by intro hz; simp [hz] at hnorm
  have hu : (rapidity k:ℂ)≠0 := (running_controls k hk).1
  let F : (ℝ × ℝ) × ℂ → ℂ := fun p => D f (rapidity p.1.1) p.2-(p.1.2:ℂ)
  have hκ : AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℂ => p.1.1) ((k,t),z₀) :=
    analyticAt_fst.comp analyticAt_fst
  have hτ : AnalyticAt ℝ (fun p : (ℝ × ℝ) × ℂ => (p.1.2:ℂ)) ((k,t),z₀) :=
    (Complex.ofRealCLM.analyticAt _).comp (analyticAt_snd.comp analyticAt_fst)
  have hρ := (StopProofs.rapidity_analytic k hk).comp_of_eq hκ rfl
  have hρc := (Complex.ofRealCLM.analyticAt _).comp hρ
  have hF : AnalyticAt ℝ F ((k,t),z₀) :=
    (WalkSteps.D_pullback_analytic f hρc analyticAt_snd hu hz0).sub hτ
  have hF0 : F ((k,t),z₀)=0 := by simp [F,hlevel]
  have hd : HasDerivAt (fun w : ℂ => F ((k,t),w)) (deriv (D f (rapidity k)) z₀) z₀ :=
    (StopProofs.D_z_analytic f (rapidity k) z₀ hz0).differentiableAt.hasDerivAt.sub_const (t:ℂ)
  have hd0 : deriv (D f (rapidity k)) z₀≠0 := by
    intro h
    apply hgrad
    simp [Dtheta,h]
  obtain ⟨z,hz,hza,hzr,hzu⟩ := StopProofs.analytic_simple_root F (k,t) z₀ _ hF hF0 hd hd0
  let speed : ℝ × ℝ → ℝ := fun kt => elapsedSlope f kt.1 (z kt)
  have hspeed : AnalyticAt ℝ speed (k,t) :=
    WalkSteps.elapsed_pullback_analytic f analyticAt_fst hza hk hu
      (by simpa only [hz] using hz0) (by simpa only [hz] using hgrad)
  have hrun : ∀ᶠ kt : ℝ × ℝ in 𝓝 (k,t), Real.sin kt.1≠0 :=
    (Real.continuous_sin.continuousAt.comp continuousAt_fst).eventually_ne hk
  have hband : ∀ᶠ kt : ℝ × ℝ in 𝓝 (k,t), |kt.2|<4 :=
    ((continuous_abs.comp continuous_snd).isOpen_preimage _ isOpen_Iio).mem_nhds ht
  have hzne : ∀ᶠ kt in 𝓝 (k,t), z kt≠0 :=
    hza.continuousAt.eventually_ne (by simpa only [hz] using hz0)
  have hroot : ∀ᶠ kt in 𝓝 (k,t), (tiedTick f kt.1 kt.2).charpoly.eval (z kt)=0 := by
    filter_upwards [hzr,hrun,hband,hzne] with kt hr hk ht hz
    rw [prop7_tied_tick_polynomial f kt.1 kt.2 hk ht (z kt) hz]
    exact mul_eq_zero_of_right _ hr
  let C : StopProofs.LocalClockChart f k t z₀ (elapsedSlope f k z₀) :=
    ⟨z,speed,hza,hspeed,hz,(by simp [speed,hz]),hroot,Eventually.of_forall (by intro kt h; rfl)⟩
  refine ⟨C,?_⟩
  have hm : ContinuousAt (fun p : (ℝ × ℝ) × ℂ => p.1) ((k,t),z₀) := continuousAt_fst
  filter_upwards [hzu,hm.tendsto.eventually hrun,hm.tendsto.eventually hband] with p hp hk ht hr
  apply hp.mp
  have hz : p.2∈tickRoots f p.1.1 p.1.2 := by
    simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hr
  have he := ((prop6a_simple f p.1.1 p.1.2 hk ht).2 p.2 hz).2.1
  simpa [F,he]

/-- The joint chart agrees with any supplied branch family at a running momentum. -/
theorem prop7_running_branch_local_analytic (f : Flux) (t : ℝ) (ht : |t|<4)
    (C : IncreasingBranches f t) (j : Fin f.q) (k : ℝ) (hk : Real.sin k≠0) :
    ∃ (z : ℝ × ℝ → ℂ) (speed : ℝ × ℝ → ℝ),
      AnalyticAt ℝ z (k,t) ∧ AnalyticAt ℝ speed (k,t) ∧
      (∀ᶠ kt in 𝓝 (k,t), (tiedTick f kt.1 kt.2).charpoly.eval (z kt)=0 ∧
        0<speed kt ∧ (Real.sin kt.1≠0 → speed kt=elapsedSlope f kt.1 (z kt))) ∧
      ∀ᶠ u in 𝓝 k, z (u,t)=C.z j u ∧ speed (u,t)=C.speed j u := by
  have hroot : C.z j k∈tickRoots f k t := by
    simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using C.root j k
  obtain ⟨L,hL⟩ := prop7_running_clock_chart f k t hk ht (C.z j k) hroot
  have hpos : 0<L.speed (k,t) := by rw [L.initial_speed,← C.running_speed j k hk]; exact C.positive j k
  refine ⟨L.z,L.speed,L.analytic_z,L.analytic_speed,?_,?_⟩
  · filter_upwards [L.root,L.running,L.analytic_speed.continuousAt.eventually_const_lt hpos] with kt hr hs hp
    exact ⟨hr,hp,hs⟩
  · have hm : Tendsto (fun u : ℝ => ((u,t),C.z j u)) (𝓝 k) (𝓝 ((k,t),C.z j k)) :=
      ((continuousAt_id.prodMk continuousAt_const).prodMk (C.analytic_z j k).continuousAt).tendsto
    have hline : Tendsto (fun u : ℝ => (u,t)) (𝓝 k) (𝓝 (k,t)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    have hsine : ∀ᶠ u in 𝓝 k, Real.sin u≠0 := Real.continuous_sin.continuousAt.eventually_ne hk
    filter_upwards [hm.eventually hL,hline.eventually L.running,hsine] with u hu hr hs
    have hz := hu (C.root j u)
    exact ⟨hz,(hr hs).trans (by rw [hz,← C.running_speed j u hs])⟩

set_option backward.isDefEq.respectTransparency false in
/-- Proposition 3.1: joint signed elapsed time on each slope-labelled zero-stop chart. -/
theorem prop7_zero_clock_chart (f : Flux) (t e : ℝ) (ht : |t|<4)
    (he : (P f).eval e=t) (s : ℂ) (hs : s=Complex.I ∨ s= -Complex.I) :
    ∃ L : StopProofs.LocalClockChart f 0 t s
      (-(4*f.q:ℝ)*((4*Complex.I*s*((((P f).derivative.eval e):ℝ):ℂ))⁻¹).re),
      HasDerivAt (fun k => L.z (k,t)) ((e:ℂ)/4) 0 ∧ ∀ v : ℝ, L.z (0,v)=s := by
  obtain ⟨g,C,hg,hformula,hg0⟩ := prop3_resolved_stop_factorization f t e ht he s hs
  have hx : t/4∈band := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  have he4 : (P f).eval e=4*(t/4) := by rw [he]; ring
  have hd : (P f).derivative.eval e≠0 :=
    ((prop1_simple_roots f (t/4) hx).2 e ((mem_levelRoots_iff f (t/4) e).mpr he4)).2
  have hs0 : s≠0 := by rcases hs with rfl | rfl <;> simp
  have hz := StopProofs.factorZ_analytic s hg
  have hzc : StopProofs.factorZ s g=C.z := funext (fun kt => (hformula kt).symm)
  have hGline : (fun v => g (0,v)) =ᶠ[𝓝 t] (fun v => (C.energy v:ℂ)) := by
    have hm : Tendsto (fun v : ℝ => ((0:ℝ),v)) (𝓝 t) (𝓝 (0,t)) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto
    filter_upwards [hm.eventually hg.eventually_analyticAt,C.slope] with v hga hslope
    have hga' : AnalyticAt ℝ (fun k : ℝ => g (k,v)) 0 :=
      hga.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have hdz := ((((hasDerivAt_id (0:ℝ)).ofReal_comp).mul hga'.differentiableAt.hasDerivAt).div_const 4).const_add s
    have hdz' : HasDerivAt (fun k => C.z (k,v)) (g (0,v)/4) 0 := by
      simpa only [← hzc,StopProofs.factorZ,Complex.ofReal_zero,zero_mul,Complex.ofReal_one,
        one_mul,add_zero,Pi.mul_apply,id_eq] using hdz
    have heq := hdz'.unique hslope
    linear_combination 4*heq
  have hPe : HasDerivAt (fun v : ℝ => (P f).eval v) ((P f).derivative.eval e) (C.energy t) := by
    rw [C.initial_energy]
    exact (P f).hasDerivAt e
  have hED := (hPe.comp t C.analytic_energy.differentiableAt.hasDerivAt).congr_of_eventuallyEq
    (show (fun v : ℝ => v) =ᶠ[𝓝 t] (fun v => (P f).eval (C.energy v)) from
      C.level.mono (fun v hv => hv.symm))
  have hEd : deriv C.energy t=1/(P f).derivative.eval e := by
    apply (eq_div_iff hd).mpr
    simpa only [mul_comm] using hED.unique (hasDerivAt_id t)
  have hGt : WalkSteps.directionalPartial g (0,1) (0,t)=
      (((P f).derivative.eval e:ℝ):ℂ)⁻¹ := by
    have hGd : HasDerivAt (fun v => g (0,v)) (WalkSteps.directionalPartial g (0,1) (0,t)) t := by
      simpa only [Function.comp_def,WalkSteps.directionalPartial] using
        hg.differentiableAt.hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_id t))
    have heq := (hGd.congr_of_eventuallyEq hGline.symm).unique C.analytic_energy.differentiableAt.hasDerivAt.ofReal_comp
    simpa only [hEd,Complex.ofReal_div,Complex.ofReal_inv,Complex.ofReal_one,one_div] using heq
  have hv := WalkSteps.levelFactorTime_analytic f s g t hs0 hg
  have hr : ∀ᶠ kt in 𝓝 ((0:ℝ),t),
      (tiedTick f kt.1 kt.2).charpoly.eval (StopProofs.factorZ s g kt)=0 := by
    simpa only [hzc] using C.root
  have hrun : ∀ᶠ kt in 𝓝 ((0:ℝ),t), Real.sin kt.1≠0 →
      WalkSteps.levelFactorTime f s g kt=elapsedSlope f kt.1 (StopProofs.factorZ s g kt) := by
    have hb : ∀ᶠ kt : ℝ × ℝ in 𝓝 (0,t), |kt.2|<4 :=
      ((continuous_abs.comp continuous_snd).isOpen_preimage _ isOpen_Iio).mem_nhds ht
    filter_upwards [hg.eventually_analyticAt,hr.eventually_nhds,hb,
      hz.continuousAt.eventually_ne (by simpa only [StopProofs.factorZ_zero] using hs0)] with kt hga hr hb hzne hk
    let Z : ℝ → ℂ := fun v => StopProofs.factorZ s g (kt.1,v)
    have hzkt : AnalyticAt ℝ (StopProofs.factorZ s g) kt :=
      analyticAt_const.add ((((Complex.ofRealCLM.analyticAt _).comp analyticAt_fst).mul hga).div_const)
    have hZa : AnalyticAt ℝ Z kt.2 :=
      hzkt.comp_of_eq (analyticAt_const.prod analyticAt_id) (by cases kt; rfl)
    have hroots : ∀ᶠ v in 𝓝 kt.2, (tiedTick f kt.1 v).charpoly.eval (Z v)=0 :=
      (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hr
    have hzmem : Z kt.2∈tickRoots f kt.1 kt.2 := by
      simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots
        (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hroots.self_of_nhds
    have hD := ((prop6a_simple f kt.1 kt.2 hk hb).2 (Z kt.2) hzmem).2.2
    have hL : (fun v => D f (rapidity kt.1) (Z v)) =ᶠ[𝓝 kt.2] (fun v => (v:ℂ)) := by
      have hband : ∀ᶠ v in 𝓝 kt.2, |v|<4 :=
        (continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds hb
      filter_upwards [hroots,hband] with v hv hb
      have hm : Z v∈tickRoots f kt.1 v := by
        simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots
          (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hv
      exact ((prop6a_simple f kt.1 v hk hb).2 (Z v) hm).2.1
    have hder := WalkSteps.local_root_derivative f (rapidity kt.1) Z kt.2 hzne hZa hD hL
    have hGd : HasDerivAt (fun v => g (kt.1,v)) (WalkSteps.directionalPartial g (0,1) kt) kt.2 := by
      simpa only [Function.comp_def,WalkSteps.directionalPartial,id_eq] using
        hga.differentiableAt.hasFDerivAt.comp_hasDerivAt kt.2
          ((hasDerivAt_const kt.2 kt.1).prodMk (hasDerivAt_id kt.2))
    have hdz := ((hGd.const_mul (kt.1:ℂ)).div_const 4).const_add s
    have heq := hder.unique hdz
    apply WalkSteps.levelFactorTime_running f s g kt hk
    have hden := mul_ne_zero Complex.I_ne_zero hzne
    dsimp only [Z] at heq
    field_simp [hD] at heq
    field_simp [hden,hD]
    linear_combination heq
  let L : StopProofs.LocalClockChart f 0 t s
      (-(4*f.q:ℝ)*((4*Complex.I*s*((((P f).derivative.eval e):ℝ):ℂ))⁻¹).re) :=
    ⟨StopProofs.factorZ s g,WalkSteps.levelFactorTime f s g,hz,hv,
      StopProofs.factorZ_zero s g t,WalkSteps.levelFactorTime_zero f s g t _ hs0 hd hGt,hr,hrun⟩
  refine ⟨L,?_,?_⟩
  · have ha : AnalyticAt ℝ (fun k : ℝ => g (k,t)) 0 :=
      hg.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    have h := ((((hasDerivAt_id (0:ℝ)).ofReal_comp).mul ha.differentiableAt.hasDerivAt).div_const 4).const_add s
    simpa only [L,StopProofs.factorZ,Pi.mul_apply,id_eq,Complex.ofReal_one,Complex.ofReal_zero,
      one_mul,zero_mul,add_zero,hg0] using h
  · intro v
    exact StopProofs.factorZ_zero s g v

/-- The two copies of all simple Harper roots enumerate the stopped local charts. -/
theorem prop7_zero_chart_family (f : Flux) (t : ℝ) (ht : |t|<4) :
    ∃ L : (i : Bool × {e : ℝ // e∈levelRoots f (t/4)}) →
      StopProofs.LocalClockChart f 0 t (StopProofs.stopSign i.1)
        (StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1)),
      (∀ i, HasDerivAt (fun k => (L i).z (k,t)) ((i.2.val:ℂ)/4) 0) ∧
      (∀ i, ∀ v : ℝ, (L i).z (0,v)=StopProofs.stopSign i.1) ∧
      ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ ζ : ℂ, ζ∈tickRoots f k t ↔ ∃ i, ζ=(L i).z (k,t) := by
  classical
  have hx : t/4∈band := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  let E := {e : ℝ // e∈levelRoots f (t/4)}
  let I := Bool × E
  letI : Fintype E := (inferInstance : Fintype ↑(levelRoots f (t/4)))
  letI : Fintype I := inferInstanceAs (Fintype (Bool × E))
  let sign := StopProofs.stopSign
  have hs : ∀ b, sign b=Complex.I ∨ sign b= -Complex.I := StopProofs.stopSign_cases
  have he : ∀ e : E, (P f).eval e.val=t := by
    intro e
    have h := (mem_levelRoots_iff f (t/4) e.val).mp e.property
    exact h.trans (by ring)
  let z₀ : I → ℂ := fun i => sign i.1
  let v₀ : I → ℝ := fun i => StopProofs.stopSpeed f i.2.val (sign i.1)
  have hL (i : I) : ∃ L : StopProofs.LocalClockChart f 0 t (z₀ i) (v₀ i),
      HasDerivAt (fun k => L.z (k,t)) ((i.2.val:ℂ)/4) 0 ∧ ∀ v : ℝ, L.z (0,v)=sign i.1 :=
    prop7_zero_clock_chart f t i.2.val ht (he i.2) (sign i.1) (hs i.1)
  let L := fun i => Classical.choose (hL i)
  have hD : ∀ i, HasDerivAt (fun k => (L i).z (k,t)) ((i.2.val:ℂ)/4) 0 :=
    fun i => (Classical.choose_spec (hL i)).1
  have hline : ∀ i, ∀ v : ℝ, (L i).z (0,v)=sign i.1 :=
    fun i => (Classical.choose_spec (hL i)).2
  have hsign : Function.Injective sign := by
    intro b c h
    cases b <;> cases c <;> first
    | rfl
    | have hi := congrArg Complex.im h; norm_num [sign,StopProofs.stopSign] at hi
  have hinj : Function.Injective (fun i : I => (z₀ i,(i.2.val:ℂ)/4)) := by
    intro i j h
    apply Prod.ext
    · exact hsign (congrArg Prod.fst h)
    · apply Subtype.ext
      have he : (i.2.val:ℂ)/4=(j.2.val:ℂ)/4 := congrArg Prod.snd h
      exact_mod_cast (show (i.2.val:ℂ)=(j.2.val:ℂ) by linear_combination 4*he)
  have hc : Fintype.card I=2*f.q := by
    simp [I,E,(prop1_simple_roots f (t/4) hx).1]
  have henum := StopProofs.clock_charts_enumerate f 0 t z₀ v₀ L
    (fun i => (i.2.val:ℂ)/4) hD hinj hc
  refine ⟨L,hD,hline,?_⟩
  filter_upwards [henum] with k hk
  intro ζ
  rw [hk]
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor <;> rintro ⟨i,hi⟩ <;> exact ⟨i,hi.symm⟩

theorem prop7_zero_complete_charts (f : Flux) (t : ℝ) (ht : |t|<4) :
    Nonempty (StopProofs.CompleteClockCharts f 0 t) := by
  classical
  letI : Fintype {e : ℝ // e∈levelRoots f (t/4)} :=
    (inferInstance : Fintype ↑(levelRoots f (t/4)))
  obtain ⟨L,hD,hline,henum⟩ := prop7_zero_chart_family f t ht
  refine ⟨⟨Bool × {e : ℝ // e∈levelRoots f (t/4)},inferInstance,
    (fun i => StopProofs.stopSign i.1),
    (fun i => StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1)),L,henum⟩⟩

/-- Differentiating reciprocity preserves the tick-phase gradient in §5. -/
theorem prop7_flip_phase_gradient (f : Flux) (u z : ℂ) (hu : u≠0) (hz : z≠0) :
    Dtheta f u⁻¹ (reciprocityPhase f/z)=Dtheta f u z := by
  have hδ : reciprocityPhase f≠0 := Complex.exp_ne_zero _
  have hnew := (StopProofs.D_z_analytic f u⁻¹ (reciprocityPhase f/z) (div_ne_zero hδ hz)).differentiableAt.hasDerivAt
  have hLeft := hnew.comp z ((hasDerivAt_const z (reciprocityPhase f)).div (hasDerivAt_id z) hz)
  have hRight := (StopProofs.D_z_analytic f u z hz).differentiableAt.hasDerivAt.neg
  have hevent : (fun w => D f u⁻¹ (reciprocityPhase f/w))=ᶠ[𝓝 z] (fun w => -D f u w) :=
    (eventually_ne_nhds hz).mono (fun w hw => (prop7_reciprocity f u w hu hw).1)
  have he := (hLeft.congr_of_eventuallyEq hevent.symm).unique hRight
  simp only [zero_mul,mul_one,zero_sub] at he
  unfold Dtheta
  field_simp [hz] at he ⊢
  linear_combination -he

/-- Reciprocity exchanges the two stops while preserving signed elapsed time. -/
theorem prop7_elapsed_flip (f : Flux) (k : ℝ) (z : ℂ) (hk : Real.sin k≠0) (hz : z≠0) :
    elapsedSlope f (Real.pi-k) (reciprocityPhase f/z)=elapsedSlope f k z := by
  have hu := (running_controls k hk).1
  have he : (rapidity (Real.pi-k):ℂ)=(rapidity k:ℂ)⁻¹ := by
    rw [StopProofs.rapidity_pi_sub,Complex.ofReal_inv]
  rw [elapsedSlope,elapsedSlope,phaseSlope,phaseSlope,Real.sin_pi_sub,he,
    prop7_flip_phase_gradient f (rapidity k) z hu hz]

/-- The tied tick root equation is carried to the opposite level by reciprocity. -/
theorem prop7_tick_root_flip (f : Flux) (k t : ℝ) (hk : Real.sin k≠0) (ht : |t|<4)
    (z : ℂ) (hr : (tiedTick f k t).charpoly.eval z=0) :
    (tiedTick f (Real.pi-k) (-t)).charpoly.eval (reciprocityPhase f/z)=0 := by
  have hzmem : z∈tickRoots f k t := by
    simpa only [tickRoots,Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hr
  obtain ⟨hnorm,hlevel,hgrad⟩ := (prop6a_simple f k t hk ht).2 z hzmem
  have hz : z≠0 := by intro h; simp [h] at hnorm
  have hδ : reciprocityPhase f≠0 := Complex.exp_ne_zero _
  have he : (rapidity (Real.pi-k):ℂ)=(rapidity k:ℂ)⁻¹ := by
    rw [StopProofs.rapidity_pi_sub,Complex.ofReal_inv]
  rw [prop7_tied_tick_polynomial f (Real.pi-k) (-t) (by simpa using hk)
    (by simpa using ht) _ (div_ne_zero hδ hz),he,
    (prop7_reciprocity f (rapidity k) z (running_controls k hk).1 hz).1,hlevel]
  simp

/-- Joint local charts at the far stop, obtained from the zero-stop charts. -/
theorem prop7_pi_clock_chart (f : Flux) (t : ℝ) (ht : |t|<4) (s : ℂ)
    (hs : s=Complex.I ∨ s= -Complex.I) (v : ℝ)
    (L : StopProofs.LocalClockChart f 0 (-t) s v) :
    ∃ R : StopProofs.LocalClockChart f Real.pi t (reciprocityPhase f/s) v,
      (∀ kt : ℝ × ℝ, R.z kt=reciprocityPhase f/L.z (Real.pi-kt.1,-kt.2)) ∧
      (∀ kt : ℝ × ℝ, R.speed kt=L.speed (Real.pi-kt.1,-kt.2)) := by
  let m : ℝ × ℝ → ℝ × ℝ := fun kt => (Real.pi-kt.1,-kt.2)
  let z : ℝ × ℝ → ℂ := fun kt => reciprocityPhase f/L.z (m kt)
  let speed : ℝ × ℝ → ℝ := fun kt => L.speed (m kt)
  have hm : AnalyticAt ℝ m (Real.pi,t) :=
    (analyticAt_const.sub analyticAt_fst).prod analyticAt_snd.neg
  have hm0 : m (Real.pi,t)=(0,-t) := by simp [m]
  have hLz : AnalyticAt ℝ (fun kt => L.z (m kt)) (Real.pi,t) := L.analytic_z.comp_of_eq hm hm0
  have hs0 : s≠0 := by rcases hs with rfl | rfl <;> simp
  have hzero : L.z (m (Real.pi,t))≠0 := by rw [hm0,L.initial_z]; exact hs0
  have hz : AnalyticAt ℝ z (Real.pi,t) := analyticAt_const.div hLz hzero
  have hv : AnalyticAt ℝ speed (Real.pi,t) := L.analytic_speed.comp_of_eq hm hm0
  have hband : ∀ᶠ kt : ℝ × ℝ in 𝓝 (Real.pi,t), |kt.2|<4 :=
    ((continuous_abs.comp continuous_snd).isOpen_preimage _ isOpen_Iio).mem_nhds ht
  have hzne : ∀ᶠ kt in 𝓝 (Real.pi,t), L.z (m kt)≠0 := hLz.continuousAt.eventually_ne hzero
  have hr : ∀ᶠ kt in 𝓝 (Real.pi,t), Real.sin kt.1≠0 →
      (tiedTick f kt.1 kt.2).charpoly.eval (z kt)=0 := by
    have hmT : Tendsto m (𝓝 (Real.pi,t)) (𝓝 (0,-t)) := by simpa only [hm0] using hm.continuousAt.tendsto
    filter_upwards [hmT.eventually L.root,hband] with kt hr ht hk
    have h := prop7_tick_root_flip f (Real.pi-kt.1) (-kt.2) (by simpa using hk)
      (by simpa using ht) (L.z (m kt)) hr
    simpa only [z,sub_sub_cancel,neg_neg] using h
  have hroot : ∀ᶠ kt in 𝓝 (Real.pi,t), (tiedTick f kt.1 kt.2).charpoly.eval (z kt)=0 :=
    StopProofs.erase_running_constraint _ _
      (StopProofs.tiedTick_root_analytic f Real.pi t ht hz).eventually_continuousAt hr
  have hrun : ∀ᶠ kt in 𝓝 (Real.pi,t), Real.sin kt.1≠0 → speed kt=elapsedSlope f kt.1 (z kt) := by
    have hmT : Tendsto m (𝓝 (Real.pi,t)) (𝓝 (0,-t)) := by simpa only [hm0] using hm.continuousAt.tendsto
    filter_upwards [hmT.eventually L.running,hzne] with kt hr hz hk
    have hsine : Real.sin (Real.pi-kt.1)≠0 := by simpa using hk
    have he := prop7_elapsed_flip f (Real.pi-kt.1) (L.z (m kt)) hsine hz
    dsimp [speed,z]
    rw [hr hsine]
    simpa only [sub_sub_cancel] using he.symm
  have hz0 : z (Real.pi,t)=reciprocityPhase f/s := by simp [z,hm0,L.initial_z]
  have hv0 : speed (Real.pi,t)=v := by simp [speed,hm0,L.initial_speed]
  let R : StopProofs.LocalClockChart f Real.pi t (reciprocityPhase f/s) v :=
    ⟨z,speed,hz,hv,hz0,hv0,hroot,hrun⟩
  exact ⟨R,(by intro kt; rfl),(by intro kt; rfl)⟩

/-- Reciprocity carries the complete zero-stop family at level -t to the far stop. -/
theorem prop7_pi_chart_family (f : Flux) (t : ℝ) (ht : |t|<4) :
    ∃ R : (i : Bool × {e : ℝ // e∈levelRoots f ((-t)/4)}) →
      StopProofs.LocalClockChart f Real.pi t (reciprocityPhase f/StopProofs.stopSign i.1)
        (StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1)),
      ∀ᶠ k in 𝓝[≠] Real.pi, ∀ ζ : ℂ, ζ∈tickRoots f k t ↔ ∃ i, ζ=(R i).z (k,t) := by
  classical
  obtain ⟨L,hD,hline,henum⟩ := prop7_zero_chart_family f (-t) (by simpa using ht)
  let E := {e : ℝ // e∈levelRoots f ((-t)/4)}
  let I := Bool × E
  letI : Fintype E := (inferInstance : Fintype ↑(levelRoots f ((-t)/4)))
  letI : Fintype I := inferInstanceAs (Fintype (Bool × E))
  let v : I → ℝ := fun i => StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1)
  have hR (i : I) : ∃ R : StopProofs.LocalClockChart f Real.pi t
      (reciprocityPhase f/StopProofs.stopSign i.1) (v i),
      (∀ kt : ℝ × ℝ, R.z kt=reciprocityPhase f/(L i).z (Real.pi-kt.1,-kt.2)) ∧
      (∀ kt : ℝ × ℝ, R.speed kt=(L i).speed (Real.pi-kt.1,-kt.2)) :=
    prop7_pi_clock_chart f t ht (StopProofs.stopSign i.1) (StopProofs.stopSign_cases i.1) (v i) (L i)
  let R := fun i => Classical.choose (hR i)
  have hRz (i : I) := (Classical.choose_spec (hR i)).1
  have hRoots : ∀ᶠ k in 𝓝 Real.pi, ∀ i : I,
      (tiedTick f k t).charpoly.eval ((R i).z (k,t))=0 := by
    apply eventually_all.mpr
    intro i
    have hm : ContinuousAt (fun k : ℝ => (k,t)) Real.pi := continuousAt_id.prodMk continuousAt_const
    exact hm.tendsto.eventually (R i).root
  have hm : Tendsto (fun k : ℝ => Real.pi-k) (𝓝[≠] Real.pi) (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : ContinuousAt (fun k : ℝ => Real.pi-k) Real.pi := continuousAt_const.sub continuousAt_id
      simpa only [sub_self] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {Real.pi}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with k hk
      change Real.pi-k≠0
      have hn : k≠Real.pi := by simpa using hk
      intro h
      apply hn
      linarith
  refine ⟨R,?_⟩
  filter_upwards [hm.eventually henum,hRoots.filter_mono nhdsWithin_le_nhds,
    StopProofs.running_punctured Real.pi] with k henum hroots hk
  intro ζ
  constructor
  · intro hζ
    have hzroot : (tiedTick f k t).charpoly.eval ζ=0 := by
      simpa only [tickRoots,Multiset.mem_toFinset,
        Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hζ
    have hz0 : ζ≠0 := by
      intro h
      have hn := ((prop6a_simple f k t hk ht).2 ζ hζ).1
      simp [h] at hn
    have hδ : reciprocityPhase f≠0 := Complex.exp_ne_zero _
    have hflip := prop7_tick_root_flip f k t hk ht ζ hzroot
    have hmζ : reciprocityPhase f/ζ∈tickRoots f (Real.pi-k) (-t) := by
      simpa only [tickRoots,Multiset.mem_toFinset,
        Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hflip
    obtain ⟨i,hi⟩ := (henum _).mp hmζ
    refine ⟨i,?_⟩
    rw [hRz]
    rw [← hi]
    field_simp
  · rintro ⟨i,rfl⟩
    simpa only [tickRoots,Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hroots i

theorem prop7_pi_complete_charts (f : Flux) (t : ℝ) (ht : |t|<4) :
    Nonempty (StopProofs.CompleteClockCharts f Real.pi t) := by
  classical
  letI : Fintype {e : ℝ // e∈levelRoots f ((-t)/4)} :=
    (inferInstance : Fintype ↑(levelRoots f ((-t)/4)))
  obtain ⟨R,henum⟩ := prop7_pi_chart_family f t ht
  refine ⟨⟨Bool × {e : ℝ // e∈levelRoots f ((-t)/4)},inferInstance,
    (fun i => reciprocityPhase f/StopProofs.stopSign i.1),
    (fun i => StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1)),R,henum⟩⟩

/-- At a running momentum all simple tick roots have complete joint clock charts. -/
theorem prop7_running_complete_charts (f : Flux) (k t : ℝ) (hk : Real.sin k≠0)
    (ht : |t|<4) : Nonempty (StopProofs.CompleteClockCharts f k t) := by
  classical
  let I := {z : ℂ // z∈tickRoots f k t}
  letI : Fintype I := (inferInstance : Fintype ↑(tickRoots f k t))
  have hL (i : I) : ∃ C : StopProofs.LocalClockChart f k t i.val (elapsedSlope f k i.val),
      ∀ᶠ p : (ℝ × ℝ) × ℂ in 𝓝 ((k,t),i.val),
        (tiedTick f p.1.1 p.1.2).charpoly.eval p.2=0 → C.z p.1=p.2 :=
    prop7_running_clock_chart f k t hk ht i.val i.property
  let L := fun i => Classical.choose (hL i)
  let d : I → ℂ := fun i => deriv (fun u => (L i).z (u,t)) k
  have hD : ∀ i, HasDerivAt (fun u => (L i).z (u,t)) (d i) k := by
    intro i
    exact ((L i).analytic_z.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).differentiableAt.hasDerivAt
  have hinj : Function.Injective (fun i : I => (i.val,d i)) := by
    intro i j h
    apply Subtype.ext
    exact congrArg Prod.fst h
  have hc : Fintype.card I=2*f.q := by simp [I,(prop6a_simple f k t hk ht).1]
  have henum := StopProofs.clock_charts_enumerate f k t (fun i : I => i.val)
    (fun i => elapsedSlope f k i.val) L d hD hinj hc
  refine ⟨⟨I,inferInstance,(fun i => i.val),(fun i => elapsedSlope f k i.val),L,?_⟩⟩
  filter_upwards [henum] with u hu
  intro ζ
  rw [hu]
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor <;> rintro ⟨i,hi⟩ <;> exact ⟨i,hi.symm⟩

/-- Local clock charts cover every momentum, including all translated stops. -/
theorem prop7_complete_clock_charts (f : Flux) (k t : ℝ) (ht : |t|<4) :
    Nonempty (StopProofs.CompleteClockCharts f k t) := by
  by_cases hk : Real.sin k≠0
  · exact prop7_running_complete_charts f k t hk ht
  · obtain ⟨n,hn|hn⟩ := StopProofs.stop_decomposition k (not_ne_iff.mp hk)
    · obtain ⟨A⟩ := prop7_zero_complete_charts f t ht
      rw [hn]
      simpa only [zero_add] using (Nonempty.intro (A.translate n))
    · obtain ⟨A⟩ := prop7_pi_complete_charts f t ht
      rw [hn]
      exact ⟨A.translate n⟩

open CategoryTheory TopologicalSpace

/-- The signed running time never vanishes on a physical simple root in §5. -/
theorem prop7_running_time_nonzero (f : Flux) (k t : ℝ) (hk : Real.sin k≠0)
    (ht : |t|<4) (z : ℂ) (hz : z∈tickRoots f k t) : elapsedSlope f k z≠0 := by
  obtain ⟨hn,hl,hg⟩ := (prop6a_simple f k t hk ht).2 z hz
  have hp : phase z.arg=z := by
    simpa only [hn,Complex.ofReal_one,one_mul,phase] using Complex.norm_mul_exp_arg_mul_I z
  have hi : (Dtheta f (rapidity k) z).im=0 := by
    rw [← hp]
    exact StopProofs.Dtheta_real f (rapidity k) z.arg
      (fun a => prop6a_trace_real f (rapidity k) (phase a) (by simp [phase,Complex.norm_exp]))
  have he : Dtheta f (rapidity k) z=((Dtheta f (rapidity k) z).re:ℂ) := by
    apply Complex.ext <;> simp [hi]
  have hr : (Dtheta f (rapidity k) z).re≠0 := by
    intro h
    apply hg
    rw [he,h]
    simp
  have hq : (f.q:ℝ)≠0 := by exact_mod_cast f.q_pos.ne'
  rw [elapsedSlope,phaseSlope,he]
  simp only [one_div,← Complex.ofReal_inv,Complex.ofReal_re]
  exact mul_ne_zero (div_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (by norm_num : (4:ℝ)≠0) hq)) hk) (inv_ne_zero hr)

/-- The complete local atlas has 2q charts with nonzero signed times, including stops. -/
theorem prop7_regular_clock_charts (f : Flux) (k t : ℝ) (ht : |t|<4) :
    ∃ A : StopProofs.CompleteClockCharts f k t,
      (∀ i, A.initial_speed i≠0) ∧ @Fintype.card A.index A.finite=2*f.q := by
  classical
  have hzero (v : ℝ) (hv : |v|<4) :
      ∃ A : StopProofs.CompleteClockCharts f 0 v,
        (∀ i, A.initial_speed i≠0) ∧ @Fintype.card A.index A.finite=2*f.q := by
    letI : Fintype {e : ℝ // e∈levelRoots f (v/4)} :=
      (inferInstance : Fintype ↑(levelRoots f (v/4)))
    obtain ⟨L,hD,hline,henum⟩ := prop7_zero_chart_family f v hv
    let A : StopProofs.CompleteClockCharts f 0 v :=
      ⟨Bool × {e : ℝ // e∈levelRoots f (v/4)},inferInstance,
        (fun i => StopProofs.stopSign i.1),
        (fun i => StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1)),L,henum⟩
    have hx : v/4∈band := by constructor <;> linarith [(abs_lt.mp hv).1,(abs_lt.mp hv).2]
    refine ⟨A,?_,?_⟩
    · intro i
      exact StopProofs.stopSpeed_ne_zero f i.2.val _ (StopProofs.stopSign_cases i.1)
        (((prop1_simple_roots f (v/4) hx).2 i.2.val i.2.property).2)
    · simp only [A,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,
        (prop1_simple_roots f (v/4) hx).1]
  have hpi : ∃ A : StopProofs.CompleteClockCharts f Real.pi t,
        (∀ i, A.initial_speed i≠0) ∧ @Fintype.card A.index A.finite=2*f.q := by
    letI : Fintype {e : ℝ // e∈levelRoots f ((-t)/4)} :=
      (inferInstance : Fintype ↑(levelRoots f ((-t)/4)))
    obtain ⟨L,henum⟩ := prop7_pi_chart_family f t ht
    let A : StopProofs.CompleteClockCharts f Real.pi t :=
      ⟨Bool × {e : ℝ // e∈levelRoots f ((-t)/4)},inferInstance,
        (fun i => reciprocityPhase f/StopProofs.stopSign i.1),
        (fun i => StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1)),L,henum⟩
    have hx : (-t)/4∈band := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
    refine ⟨A,?_,?_⟩
    · intro i
      exact StopProofs.stopSpeed_ne_zero f i.2.val _ (StopProofs.stopSign_cases i.1)
        (((prop1_simple_roots f ((-t)/4) hx).2 i.2.val i.2.property).2)
    · simp only [A,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,
        (prop1_simple_roots f ((-t)/4) hx).1]
  by_cases hk : Real.sin k≠0
  · let I := {z : ℂ // z∈tickRoots f k t}
    letI : Fintype I := (inferInstance : Fintype ↑(tickRoots f k t))
    have hL (i : I) := prop7_running_clock_chart f k t hk ht i.val i.property
    let L := fun i => Classical.choose (hL i)
    let d : I → ℂ := fun i => deriv (fun u => (L i).z (u,t)) k
    have hd : ∀ i, HasDerivAt (fun u => (L i).z (u,t)) (d i) k := by
      intro i
      exact ((L i).analytic_z.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).differentiableAt.hasDerivAt
    have hinj : Function.Injective (fun i : I => (i.val,d i)) := by
      intro i j h
      exact Subtype.ext (congrArg Prod.fst h)
    have hc : Fintype.card I=2*f.q := by simp [I,(prop6a_simple f k t hk ht).1]
    have he := StopProofs.clock_charts_enumerate f k t (fun i : I => i.val)
      (fun i => elapsedSlope f k i.val) L d hd hinj hc
    let A : StopProofs.CompleteClockCharts f k t :=
      ⟨I,inferInstance,(fun i => i.val),(fun i => elapsedSlope f k i.val),L,by
        filter_upwards [he] with u hu
        intro ζ
        rw [hu]
        simp only [Finset.mem_image,Finset.mem_univ,true_and]
        constructor <;> rintro ⟨i,hi⟩ <;> exact ⟨i,hi.symm⟩⟩
    exact ⟨A,(fun i => prop7_running_time_nonzero f k t hk ht i.val i.property),hc⟩
  · obtain ⟨n,hn|hn⟩ := StopProofs.stop_decomposition k (not_ne_iff.mp hk)
    · obtain ⟨A,ha,hc⟩ := hzero t ht
      have hk' : k=0+(n:ℝ)*(2*Real.pi) := by simpa only [zero_add] using hn
      rw [hk']
      exact ⟨A.translate n,ha,hc⟩
    · obtain ⟨A,ha,hc⟩ := hpi
      rw [hn]
      exact ⟨A.translate n,ha,hc⟩

/-- Every positive analytic clock germ extends across a common connected neighbourhood. -/
theorem prop7_clock_germ_neighbourhoods (f : Flux) (t : ℝ) (ht : |t|<4) :
    ∀ a : ℝ, ∃ U : Opens ℝ, a∈U ∧ _root_.IsPreconnected (U : Set ℝ) ∧
      ∀ y (hy : y∈U), Function.Surjective
        ((StopProofs.branchPresheaf (StopProofs.clockAdmissible f t)).germ U y hy) := by
  intro a
  obtain ⟨A,hne,hc⟩ := prop7_regular_clock_charts f a t ht
  letI : Fintype A.index := A.finite
  have hline : AnalyticAt ℝ (fun k : ℝ => (k,t)) a := analyticAt_id.prod analyticAt_const
  apply StopProofs.clock_local_germ_surjective f t a
    (fun i k => (A.chart i).z (k,t)) (fun i k => (A.chart i).speed (k,t))
    (fun i => (A.chart i).analytic_z.comp_of_eq hline rfl)
    (fun i => (A.chart i).analytic_speed.comp_of_eq hline rfl)
    (fun i => by rw [(A.chart i).initial_speed]; exact hne i)
    (fun i => hline.continuousAt.tendsto.eventually (A.chart i).root)
    (fun i => hline.continuousAt.tendsto.eventually (A.chart i).running)
  filter_upwards [A.enumerate] with u hu z hz
  exact (hu z).mp hz

/-- Exactly one of the two stopped phase copies has increasing signed time. -/
theorem prop7_positive_stop_copy (f : Flux) (e : ℝ) (hd : (P f).derivative.eval e≠0) :
    ∃! b : Bool, 0<StopProofs.stopSpeed f e (StopProofs.stopSign b) := by
  have hq : (0:ℝ)<f.q := by exact_mod_cast f.q_pos
  rcases hd.lt_or_gt with hn | hp
  · have hpos : 0< -(f.q:ℝ)/(P f).derivative.eval e :=
      div_pos_of_neg_of_neg (neg_neg_of_pos hq) hn
    have hneg : (f.q:ℝ)/(P f).derivative.eval e<0 := div_neg_of_pos_of_neg hq hn
    refine ⟨false,?_,?_⟩
    · simpa only [StopProofs.stopSign,Bool.false_eq_true,↓reduceIte,
        StopProofs.stopSpeed_negI f e hd] using hpos
    · intro b hb
      cases b
      · rfl
      · have hh : 0<(f.q:ℝ)/(P f).derivative.eval e := by
          simpa only [StopProofs.stopSign,↓reduceIte,StopProofs.stopSpeed_I f e hd] using hb
        exact (not_lt_of_ge hneg.le hh).elim
  · have hpos : 0<(f.q:ℝ)/(P f).derivative.eval e := div_pos hq hp
    have hneg : -(f.q:ℝ)/(P f).derivative.eval e<0 := div_neg_of_neg_of_pos
      (neg_neg_of_pos hq) hp
    refine ⟨true,?_,?_⟩
    · simpa only [StopProofs.stopSign,↓reduceIte,StopProofs.stopSpeed_I f e hd] using hpos
    · intro b hb
      cases b
      · have hh : 0< -(f.q:ℝ)/(P f).derivative.eval e := by
          simpa only [StopProofs.stopSign,Bool.false_eq_true,↓reduceIte,
            StopProofs.stopSpeed_negI f e hd] using hb
        exact (not_lt_of_ge hneg.le hh).elim
      · rfl

set_option backward.isDefEq.respectTransparency false in
/-- §3.2 before Proposition 3.1: the 2q ordered simple physical zeros
have alternating derivative signs and hence q elapsed-time slopes of each sign. -/
theorem prop7_running_branch_count (f : Flux) (k t : ℝ) (hk : Real.sin k≠0) (ht : |t|<4) :
    ((tickRoots f k t).filter (fun z => 0<elapsedSlope f k z)).card=f.q ∧
    ((tickRoots f k t).filter (fun z => elapsedSlope f k z<0)).card=f.q := by
  have hr := prop6a_simple f k t hk ht
  have hreal (θ : ℝ) : (D f (rapidity k) (phase θ)).im=0 :=
    prop6a_trace_real f (rapidity k) (phase θ) (by simp [phase,Complex.norm_exp])
  apply WalkSteps.running_sign_count f k t hk hr.1 hr.2 hreal
  intro θ
  constructor
  · intro hθ
    have hlevel : D f (rapidity k) (phase θ)=(t:ℂ) := by
      apply Complex.ext
      · simpa only [Complex.ofReal_re] using hθ
      · simpa only [Complex.ofReal_im] using hreal θ
    have hpoly : (tiedTick f k t).charpoly.eval (phase θ)=0 := by
      rw [prop7_tied_tick_polynomial f k t hk ht (phase θ) (Complex.exp_ne_zero _),hlevel,sub_self,mul_zero]
    simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots
      (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hpoly
  · intro hθ
    simpa only [Complex.ofReal_re] using congrArg Complex.re ((hr.2 (phase θ) hθ).2.1)

set_option backward.isDefEq.respectTransparency false in
/-- §3.2: continue the positive running germs after the alternation count. -/
theorem prop7_global_positive_sections (f : Flux) (t : ℝ) (ht : |t|<4) :
    ∃ S : Fin f.q → StopProofs.BranchSection (StopProofs.clockAdmissible f t) ⊤,
      ∀ x : ℝ, Function.Bijective (fun j =>
        (StopProofs.branchPresheaf (StopProofs.clockAdmissible f t)).germ ⊤ x (by trivial) (S j)) := by
  classical
  let a := Real.pi/2
  have hk : Real.sin a≠0 := by simp [a]
  let I := {z : ℂ // z∈tickRoots f a t}
  let L (i : I) := Classical.choose (prop7_running_clock_chart f a t hk ht i.val i.property)
  let Z : I → ℝ → ℂ := fun i k => (L i).z (k,t)
  let V : I → ℝ → ℝ := fun i k => (L i).speed (k,t)
  have ha : AnalyticAt ℝ (fun k : ℝ => (k,t)) a := analyticAt_id.prod analyticAt_const
  have hZi (i : I) : Z i a=i.val := (L i).initial_z
  have hVi (i : I) : V i a=elapsedSlope f a i.val := (L i).initial_speed
  have hi : Function.Injective (fun i => Z i a) := by
    intro i j hij
    exact Subtype.ext (by simpa only [hZi] using hij)
  let d : I → ℂ := fun i => deriv (Z i) a
  have hD (i : I) : HasDerivAt (Z i) (d i) a :=
    ((L i).analytic_z.comp_of_eq ha rfl).differentiableAt.hasDerivAt
  have hinj : Function.Injective (fun i : I => (i.val,d i)) := by
    intro i j hij
    exact Subtype.ext (congrArg Prod.fst hij)
  have henum := StopProofs.clock_charts_enumerate f a t (fun i : I => i.val)
    (fun i => elapsedSlope f a i.val) L d hD hinj (by simp [I,(prop6a_simple f a t hk ht).1])
  apply WalkSteps.positive_family_at f t a (prop7_clock_germ_neighbourhoods f t ht) Z V
    (fun i => (L i).analytic_z.comp_of_eq ha rfl)
    (fun i => (L i).analytic_speed.comp_of_eq ha rfl)
    (fun i => ha.continuousAt.tendsto.eventually (L i).root)
    (fun i => ha.continuousAt.tendsto.eventually (L i).running)
    (henum.mono (fun k hk z hz => by
      rw [hk] at hz
      obtain ⟨i,hi,hiz⟩ := Finset.mem_image.mp hz
      exact ⟨i,hiz.symm⟩)) hi
  let J := {i : I // 0<V i a}
  let E : J ≃ ↑((tickRoots f a t).filter (fun z => 0<elapsedSlope f a z)) := {
    toFun := fun i => ⟨i.val.val,Finset.mem_filter.mpr ⟨i.val.property,by
      rw [← hVi i.val]; exact i.property⟩⟩
    invFun := fun z => ⟨⟨z.val,(Finset.mem_filter.mp z.property).1⟩,by
      rw [hVi]; exact (Finset.mem_filter.mp z.property).2⟩
    left_inv := by intro i; rfl
    right_inv := by intro z; rfl }
  calc
    Fintype.card J = Fintype.card ↑((tickRoots f a t).filter (fun z => 0<elapsedSlope f a z)) :=
      Fintype.card_congr E
    _ = f.q := by rw [Fintype.card_coe]; exact (prop7_running_branch_count f a t hk ht).1

/-- The continued positive sections enumerate exactly the increasing running roots. -/
theorem prop7_global_sections_running (f : Flux) (t : ℝ) (ht : |t|<4)
    (S : Fin f.q → StopProofs.BranchSection (StopProofs.clockAdmissible f t) ⊤)
    (hbij : ∀ x : ℝ, Function.Bijective (fun j =>
      (StopProofs.branchPresheaf (StopProofs.clockAdmissible f t)).germ ⊤ x (by trivial) (S j))) :
    (∀ j k, ‖((S j).val k).1‖=1) ∧
    (∀ k, Real.sin k≠0 → Function.Injective (fun j => ((S j).val k).1)) ∧
    (∀ k, Real.sin k≠0 → ∀ ζ∈tickRoots f k t,
      0<elapsedSlope f k ζ ↔ ∃ j, ζ=((S j).val k).1) := by
  have haZ (j : Fin f.q) (k : ℝ) : AnalyticAt ℝ (fun u => ((S j).val u).1) k :=
    analyticAt_fst.comp ((S j).analytic k (by trivial))
  have haV (j : Fin f.q) (k : ℝ) : AnalyticAt ℝ (fun u => ((S j).val u).2) k :=
    analyticAt_snd.comp ((S j).analytic k (by trivial))
  have hadm (j : Fin f.q) (k : ℝ) := (S j).admissible k (by trivial)
  have hroot (j : Fin f.q) (k : ℝ) : ((S j).val k).1∈tickRoots f k t := by
    simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots
      (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using (hadm j k).1
  refine ⟨?_,?_,?_⟩
  · intro j k
    have he : ∀ᶠ u in 𝓝[≠] k, ‖((S j).val u).1‖=1 := by
      filter_upwards [StopProofs.running_punctured k] with u hu
      exact ((prop6a_simple f u t hu ht).2 _ (hroot j u)).1
    exact tendsto_nhds_unique
      (((haZ j k).continuousAt.norm.mono_left nhdsWithin_le_nhds).congr' he)
      tendsto_const_nhds
  · intro k hk i j hij
    obtain ⟨L,hunique⟩ := prop7_running_clock_chart f k t hk ht _ (hroot i k)
    have hmatch (l : Fin f.q) (hl : ((S l).val k).1=((S i).val k).1) :
        (fun u => ((S l).val u).1)=ᶠ[𝓝 k] (fun u => L.z (u,t)) := by
      have hm : Tendsto (fun u => ((u,t),((S l).val u).1)) (𝓝 k)
          (𝓝 ((k,t),((S i).val k).1)) := by
        simpa only [hl,id_eq] using! ((continuousAt_id.prodMk continuousAt_const).prodMk
          (haZ l k).continuousAt).tendsto
      filter_upwards [hm.eventually hunique] with u hu
      exact (hu (hadm l u).1).symm
    have hz := (hmatch i rfl).trans (hmatch j hij.symm).symm
    have hv := StopProofs.clock_speed_germ f _ _ _ _ k
      (haV i k).continuousAt (haV j k).continuousAt hz
      (Eventually.of_forall (fun u => (hadm i u).2.2))
      (Eventually.of_forall (fun u => (hadm j u).2.2))
    apply (hbij k).injective
    apply StopProofs.branch_germ_eq_of_eventuallyEq _ k (by trivial) (by trivial) (S i) (S j)
    filter_upwards [hz,hv] with u hz hv
    exact Prod.ext hz hv
  · intro k hk ζ hζ
    constructor
    · intro hp
      obtain ⟨L,hunique⟩ := prop7_running_clock_chart f k t hk ht ζ hζ
      have hline : AnalyticAt ℝ (fun u : ℝ => (u,t)) k := analyticAt_id.prod analyticAt_const
      have hp' : 0<L.speed (k,t) := by rw [L.initial_speed]; exact hp
      obtain ⟨U,hkU,s,hs⟩ := StopProofs.clock_section_exists f t k
        (fun u => L.z (u,t)) (fun u => L.speed (u,t))
        (L.analytic_z.comp_of_eq hline rfl) (L.analytic_speed.comp_of_eq hline rfl) hp'
        (hline.continuousAt.tendsto.eventually L.root)
        (hline.continuousAt.tendsto.eventually L.running)
      obtain ⟨j,hj⟩ := (hbij k).surjective
        ((StopProofs.branchPresheaf (StopProofs.clockAdmissible f t)).germ U k hkU s)
      have he := StopProofs.branch_germ_eventuallyEq _ k (by trivial) hkU (S j) s hj
      refine ⟨j,?_⟩
      have he0 : (S j).val k=(L.z (k,t),L.speed (k,t)) :=
        he.self_of_nhds.trans hs.self_of_nhds
      exact L.initial_z.symm.trans (congrArg Prod.fst he0).symm
    · rintro ⟨j,hj⟩
      rw [hj,← (hadm j k).2.2 hk]
      exact (hadm j k).2.1

/-- Positive global sections retain their slope labels and nonzero weights at both stops. -/
theorem prop7_global_section_stops (f : Flux) (t : ℝ) (ht : |t|<4)
    (S : StopProofs.BranchSection (StopProofs.clockAdmissible f t) ⊤) :
    (∃ e : ℝ, (P f).eval e=t ∧
      ((S.val 0).1=Complex.I ∨ (S.val 0).1= -Complex.I) ∧
      HasDerivAt (fun k => (S.val k).1) ((e:ℂ)/4) 0 ∧ (S.val 0).2=rootWeight f e) ∧
    (∃ e : ℝ, (P f).eval e= -t ∧ (S.val Real.pi).2=rootWeight f e) := by
  classical
  constructor
  · letI : Fintype {e : ℝ // e∈levelRoots f (t/4)} :=
      (inferInstance : Fintype ↑(levelRoots f (t/4)))
    obtain ⟨L,hD,hline,henum⟩ := prop7_zero_chart_family f t ht
    have ha : AnalyticAt ℝ (fun k : ℝ => (k,t)) 0 := analyticAt_id.prod analyticAt_const
    obtain ⟨i,hi,hpos⟩ := StopProofs.clock_section_matches_at f t 0
      (fun i k => (L i).z (k,t)) (fun i k => (L i).speed (k,t))
      (fun i => (L i).analytic_z.comp_of_eq ha rfl)
      (fun i => (L i).analytic_speed.comp_of_eq ha rfl)
      (fun i => ha.continuousAt.tendsto.eventually (L i).running)
      (henum.mono (fun k hk z hz => (hk z).mp hz)) S
    have hz : (fun k => (S.val k).1)=ᶠ[𝓝 (0:ℝ)] (fun k => (L i).z (k,t)) :=
      hi.mono (fun _ h => congrArg Prod.fst h)
    have hv : (S.val 0).2=StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1) :=
      (congrArg Prod.snd hi.self_of_nhds).trans (L i).initial_speed
    have he := (mem_levelRoots_iff f (t/4) i.2.val).mp i.2.property
    have hx : t/4∈band := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
    have hd := ((prop1_simple_roots f (t/4) hx).2 i.2.val i.2.property).2
    refine ⟨i.2.val,he.trans (by ring),?_,(hD i).congr_of_eventuallyEq hz,?_⟩
    · have hzero : (S.val 0).1=StopProofs.stopSign i.1 :=
        (congrArg Prod.fst hi.self_of_nhds).trans (L i).initial_z
      rw [hzero]
      exact StopProofs.stopSign_cases i.1
    · have habs := StopProofs.stopSpeed_abs f i.2.val _ (StopProofs.stopSign_cases i.1) hd
      rw [← hv,abs_of_pos (S.admissible 0 (by trivial)).2.1] at habs
      exact habs
  · letI : Fintype {e : ℝ // e∈levelRoots f ((-t)/4)} :=
      (inferInstance : Fintype ↑(levelRoots f ((-t)/4)))
    obtain ⟨L,henum⟩ := prop7_pi_chart_family f t ht
    have ha : AnalyticAt ℝ (fun k : ℝ => (k,t)) Real.pi := analyticAt_id.prod analyticAt_const
    obtain ⟨i,hi,hpos⟩ := StopProofs.clock_section_matches_at f t Real.pi
      (fun i k => (L i).z (k,t)) (fun i k => (L i).speed (k,t))
      (fun i => (L i).analytic_z.comp_of_eq ha rfl)
      (fun i => (L i).analytic_speed.comp_of_eq ha rfl)
      (fun i => ha.continuousAt.tendsto.eventually (L i).running)
      (henum.mono (fun k hk z hz => (hk z).mp hz)) S
    have hv : (S.val Real.pi).2=StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1) :=
      (congrArg Prod.snd hi.self_of_nhds).trans (L i).initial_speed
    have he := (mem_levelRoots_iff f ((-t)/4) i.2.val).mp i.2.property
    have hx : (-t)/4∈band := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
    have hd := ((prop1_simple_roots f ((-t)/4) hx).2 i.2.val i.2.property).2
    refine ⟨i.2.val,he.trans (by ring),?_⟩
    have habs := StopProofs.stopSpeed_abs f i.2.val _ (StopProofs.stopSign_cases i.1) hd
    rw [← hv,abs_of_pos (S.admissible Real.pi (by trivial)).2.1] at habs
    exact habs

set_option backward.isDefEq.respectTransparency false in
/-- §3.2 after (3.4): zero total phase derivative from det W = 1. -/
theorem prop7_zero_complex_phase (f : Flux) (k t : ℝ) (hk : Real.sin k≠0)
    (ht : |t|<4) : ∑ z ∈ tickRoots f k t, (1/Dtheta f (rapidity k) z)=0 := by
  classical
  let I := {z : ℂ // z∈tickRoots f k t}
  let L (i : I) := Classical.choose (prop7_running_clock_chart f k t hk ht i.val i.property)
  let Z (i : I) (v : ℝ) : ℂ := (L i).z (k,v)
  have ha (i : I) : AnalyticAt ℝ (Z i) t :=
    (L i).analytic_z.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hz (i : I) : Z i t=i.val := (L i).initial_z
  have hi : Function.Injective (fun i : I => Z i t) := by
    intro i j h
    apply Subtype.ext
    simpa only [hz] using h
  have hr : ∀ᶠ v in 𝓝 t, ∀ i : I, (tiedTick f k v).charpoly.eval (Z i v)=0 :=
    eventually_all.mpr (fun i => (continuousAt_const.prodMk continuousAt_id).tendsto.eventually (L i).root)
  have hb : ∀ᶠ v in 𝓝 t, |v|<4 :=
    (continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds ht
  have hd (i : I) : HasDerivAt (Z i)
      (Complex.I*Z i t*(1/Dtheta f (rapidity k) (Z i t))) t := by
    obtain ⟨hn, -, hD⟩ := (prop6a_simple f k t hk ht).2 i.val i.property
    apply WalkSteps.local_root_derivative f (rapidity k) (Z i) t
      (by rw [hz]; intro h; simp [h] at hn) (ha i) (by rwa [hz])
    filter_upwards [hr,hb] with v hr hv
    have hm : Z i v∈tickRoots f k v := by
      simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots
        (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hr i
    exact ((prop6a_simple f k v hk hv).2 (Z i v) hm).2.1
  have hp : (fun v => ∏ i : I, Z i v) =ᶠ[𝓝 t] (fun _ => (1:ℂ)) := by
    filter_upwards [hr,StopProofs.eventually_injective_values Z t
      (fun i => (ha i).continuousAt) hi] with v hr hi
    rw [WalkSteps.full_root_product (tiedTick f k v) (fun i => Z i v) hi hr
      (by simp [I,(prop6a_simple f k t hk ht).1,Fintype.card_prod]), tiedTick, tick_det]
  have hsum := WalkSteps.zero_log_derivative Z
    (fun i => 1/Dtheta f (rapidity k) (Z i t)) t hd hp
  have hsum' : (∑ i : I, 1/Dtheta f (rapidity k) i.val)=0 := by
    simpa only [hz] using hsum
  have hcoerce : (∑ i : I, 1/Dtheta f (rapidity k) i.val) =
      ∑ z ∈ tickRoots f k t, 1/Dtheta f (rapidity k) z :=
    Finset.sum_coe_sort (tickRoots f k t) (fun z : ℂ => 1/Dtheta f (rapidity k) z)
  exact hcoerce.symm.trans hsum'

theorem prop7_zero_total_phase (f : Flux) (k t : ℝ) (hk : Real.sin k ≠ 0)
    (ht : |t| < 4) : ∑ z ∈ tickRoots f k t, phaseSlope f k z = 0 := by
  have h := congrArg Complex.re (prop7_zero_complex_phase f k t hk ht)
  simpa [phaseSlope] using h
theorem prop7_positive_time (f : Flux) (k t : ℝ) (hk : Real.sin k ≠ 0)
    (ht : |t| < 4) : R f k t =
    ∑ z ∈ (tickRoots f k t).filter (fun z => 0 < elapsedSlope f k z),
      elapsedSlope f k z := by
  classical
  have hs : ∑ z ∈ tickRoots f k t, elapsedSlope f k z = 0 := by
    simp only [elapsedSlope, ← Finset.mul_sum, prop7_zero_total_phase f k t hk ht, mul_zero]
  have hp : 2*(∑ z ∈ (tickRoots f k t).filter (fun z => 0<elapsedSlope f k z),
      elapsedSlope f k z) = ∑ z ∈ tickRoots f k t, |elapsedSlope f k z| := by
    have hh : 2*(∑ z ∈ (tickRoots f k t).filter (fun z => 0<elapsedSlope f k z),
        elapsedSlope f k z) =
        (∑ z ∈ tickRoots f k t, |elapsedSlope f k z|) +
        ∑ z ∈ tickRoots f k t, elapsedSlope f k z := by
      rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases h : 0<elapsedSlope f k z
      · simp [h, abs_of_pos h]; ring
      · simp [h, abs_of_nonpos (le_of_not_gt h)]
    simpa [hs] using hh
  have habs : (∑ z ∈ tickRoots f k t, |elapsedSlope f k z|) =
      (4*f.q:ℝ)/|Real.sin k| * ∑ z ∈ tickRoots f k t, |phaseSlope f k z| := by
    simp only [elapsedSlope, abs_mul, abs_div, abs_neg,
      abs_of_nonneg (by positivity : (0:ℝ)≤4*f.q), Finset.mul_sum]
  rw [habs] at hp
  rw [R, if_neg hk, runningR]
  have he : (4*f.q:ℝ)/|Real.sin k| * (∑ z ∈ tickRoots f k t, |phaseSlope f k z|)=
      2*((2*f.q:ℝ)/|Real.sin k| * (∑ z ∈ tickRoots f k t, |phaseSlope f k z|)) := by ring
  rw [he] at hp
  linarith

/-- The global increasing sections sum to the scan density, also at every stop. -/
theorem prop7_global_sections_density (f : Flux) (t : ℝ) (ht : |t|<4)
    (S : Fin f.q → StopProofs.BranchSection (StopProofs.clockAdmissible f t) ⊤)
    (hdist : ∀ k, Real.sin k≠0 → Function.Injective (fun j => ((S j).val k).1))
    (hex : ∀ k, Real.sin k≠0 → ∀ ζ∈tickRoots f k t,
      0<elapsedSlope f k ζ ↔ ∃ j, ζ=((S j).val k).1) :
    ∀ k, R f k t=∑ j, ((S j).val k).2 := by
  classical
  have hrun (k : ℝ) (hk : Real.sin k≠0) : R f k t=∑ j, ((S j).val k).2 := by
    have hset : (tickRoots f k t).filter (fun z => 0<elapsedSlope f k z)=
        Finset.univ.image (fun j => ((S j).val k).1) := by
      ext ζ
      simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨hz,hp⟩
        obtain ⟨j,hj⟩ := (hex k hk ζ hz).mp hp
        exact ⟨j,hj.symm⟩
      · rintro ⟨j,rfl⟩
        have h := (S j).admissible k (by trivial)
        refine ⟨?_,?_⟩
        · simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots
            (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using h.1
        · rw [← h.2.2 hk]
          exact h.2.1
    rw [prop7_positive_time f k t hk ht,hset,
      Finset.sum_image (by intro i _ j _ hij; exact hdist k hk hij)]
    apply Finset.sum_congr rfl
    intro j hj
    exact ((S j).admissible k (by trivial)).2.2 hk |>.symm
  intro k
  apply StopProofs.R_eq_of_running f t k (fun u => ∑ j, ((S j).val u).2)
  · exact tendsto_finsetSum _ (fun j _ =>
      (analyticAt_snd.comp ((S j).analytic k (by trivial))).continuousAt.tendsto)
  · exact Eventually.of_forall (fun u hu => by simpa only [R,if_neg hu] using hrun u hu)

theorem prop7_increasing_branches (f : Flux) (t : ℝ) (ht : |t| < 4) :
    Nonempty (IncreasingBranches f t) := by
  classical
  obtain ⟨S,hbij⟩ := prop7_global_positive_sections f t ht
  obtain ⟨hunit,hdist,hex⟩ := prop7_global_sections_running f t ht S hbij
  have hperiod : ∀ x v, StopProofs.clockAdmissible f t (x+2*Real.pi) v ↔
      StopProofs.clockAdmissible f t x v := by
    intro x v
    simp only [StopProofs.clockAdmissible,StopProofs.tiedTick_add_turn,
      Real.sin_add_two_pi,StopProofs.elapsed_add_turn f x t v.1]
  obtain ⟨σ,hσ⟩ := StopProofs.global_section_monodromy (StopProofs.clockAdmissible f t)
    (2*Real.pi) hperiod S (hbij 0)
  refine ⟨{
    z := fun j k => ((S j).val k).1
    speed := fun j k => ((S j).val k).2
    analytic_z := fun j k => analyticAt_fst.comp ((S j).analytic k (by trivial))
    analytic_speed := fun j k => analyticAt_snd.comp ((S j).analytic k (by trivial))
    root := fun j k => ((S j).admissible k (by trivial)).1
    unit := hunit
    positive := fun j k => ((S j).admissible k (by trivial)).2.1
    running_speed := fun j k => ((S j).admissible k (by trivial)).2.2
    distinct := hdist
    exhaustive := hex
    zero_stop := fun j => (prop7_global_section_stops f t ht (S j)).1
    pi_stop := fun j => (prop7_global_section_stops f t ht (S j)).2
    density := prop7_global_sections_density f t ht S hdist hex
    monodromy := σ
    turn_z := fun j k => congrArg Prod.fst (hσ j k)
    turn_speed := fun j k => congrArg Prod.snd (hσ j k)
  }⟩
theorem prop7_branch_local_analytic (f : Flux) (t : ℝ) (ht : |t| < 4)
    (C : IncreasingBranches f t) (j : Fin f.q) (k₀ : ℝ) :
    ∃ (z : ℝ × ℝ → ℂ) (speed : ℝ × ℝ → ℝ),
      AnalyticAt ℝ z (k₀,t) ∧ AnalyticAt ℝ speed (k₀,t) ∧
      (∀ᶠ kt in 𝓝 (k₀,t), (tiedTick f kt.1 kt.2).charpoly.eval (z kt) = 0 ∧
        0 < speed kt ∧ (Real.sin kt.1 ≠ 0 → speed kt = elapsedSlope f kt.1 (z kt))) ∧
      ∀ᶠ k in 𝓝 k₀, z (k,t) = C.z j k ∧ speed (k,t) = C.speed j k := by
  classical
  obtain ⟨A⟩ := prop7_complete_clock_charts f k₀ t ht
  letI : Fintype A.index := A.finite
  have he : ∀ᶠ k in 𝓝[≠] k₀,
      tickRoots f k t=Finset.univ.image (fun i => (A.chart i).z (k,t)) := by
    filter_upwards [A.enumerate] with k hk
    ext ζ
    rw [hk ζ]
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor <;> rintro ⟨i,hi⟩ <;> exact ⟨i,hi.symm⟩
  exact StopProofs.joint_chart_of_enumeration f k₀ t A.initial_z A.initial_speed A.chart he
    (C.z j) (C.speed j) (C.analytic_z j k₀) (C.analytic_speed j k₀)
    (Eventually.of_forall (C.root j))
    (Eventually.of_forall (fun k hk => C.running_speed j k hk)) (C.positive j k₀)
theorem prop3_one_site_branch_speed (f : Flux) (hq : f.q = 1) (x : ℝ)
    (hx : x ∈ band) (C : IncreasingBranches f (4*x)) (j : Fin f.q) (k : ℝ) :
    (C.speed j k)⁻¹ = delta x k := by
  have hrunning : ∀ a : ℝ, Real.sin a ≠ 0 → (C.speed j a)⁻¹=delta x a := by
    intro a ha
    have hz : C.z j a ∈ tickRoots f a (4*x) := by
      simpa [tickRoots, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero] using C.root j a
    rw [C.running_speed j a ha]
    exact prop3_one_site_speed f hq a x hx ha (C.z j a) hz
      (by rw [← C.running_speed j a ha]; exact C.positive j a)
  by_cases hk : Real.sin k≠0
  · exact hrunning k hk
  · have hk0 : Real.sin k=0 := not_ne_iff.mp hk
    have hc : Real.cos k≠0 := by
      intro hc
      have h := Real.sin_sq_add_cos_sq k
      simp [hk0, hc] at h
    have he : ∀ᶠ a in 𝓝[≠] k, (C.speed j a)⁻¹=delta x a := by
      filter_upwards [(Real.hasDerivAt_sin k).eventually_ne hc] with a ha
      exact hrunning a (by simpa [hk0] using ha)
    have hleft := ((C.analytic_speed j k).continuousAt.inv₀ (C.positive j k).ne').mono_left
      (nhdsWithin_le_nhds (s := {k}ᶜ))
    have hright : Tendsto (delta x) (𝓝[≠] k) (𝓝 (delta x k)) :=
      (show Continuous (delta x) by unfold delta; fun_prop).continuousAt.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (hleft.congr' he) hright
/-- Each cycle of the branch permutation is a closed, positive-time circuit. -/
theorem prop7_branch_circuit (f : Flux) (t : ℝ) (C : IncreasingBranches f t) (j : Fin f.q) :
    ∃ n : ℕ, 0 < n ∧ n ≤ f.q ∧ (C.monodromy^[n]) j = j ∧
      (∀ m : ℕ, 0 < m → m < n → (C.monodromy^[m]) j ≠ j) ∧
      (∀ k, C.z j (k+2*Real.pi*n) = C.z j k ∧
        C.speed j (k+2*Real.pi*n) = C.speed j k) ∧
      0 < ∫ k in (0:ℝ)..2*Real.pi*n, C.speed j k := by
  let σ : Fin f.q → Fin f.q := C.monodromy
  let n := Function.minimalPeriod σ j
  have hpos : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts
    (C.monodromy.injective.mem_periodicPts j)
  have hle : n ≤ f.q := by simpa [n] using (Function.minimalPeriod_le_card (f := σ) (x := j))
  have hret : (σ^[n]) j = j := Function.isPeriodicPt_minimalPeriod σ j
  refine ⟨n, hpos, hle, hret, ?_, ?_, ?_⟩
  · intro m hm hmn heq
    have h : Function.IsPeriodicPt σ m j := heq
    exact (not_le.mpr hmn) (h.minimalPeriod_le hm)
  · have hturn : ∀ m : ℕ, ∀ i : Fin f.q, ∀ k : ℝ,
        C.z i (k+2*Real.pi*m) = C.z ((σ^[m]) i) k ∧
        C.speed i (k+2*Real.pi*m) = C.speed ((σ^[m]) i) k := by
      intro m
      induction m with
      | zero => intro i k; simp
      | succ m ih =>
        intro i k
        have he : k+2*Real.pi*(m+1 : ℕ) = (k+2*Real.pi*m)+2*Real.pi := by push_cast; ring
        rw [he, C.turn_z, C.turn_speed]
        simpa [σ, Function.iterate_succ_apply] using ih (C.monodromy i) k
    intro k
    simpa [hret] using hturn n j k
  · have hab : (0:ℝ) < 2*Real.pi*n := by positivity
    apply intervalIntegral.integral_pos hab
    · exact (continuous_iff_continuousAt.mpr fun k => (C.analytic_speed j k).continuousAt).continuousOn
    · intro k hk
      exact (C.positive j k).le
    · exact ⟨0, ⟨le_rfl, hab.le⟩, C.positive j 0⟩

set_option maxHeartbeats 200000

/-- The absolute clock sum is unchanged by the reciprocity exchange. -/
theorem prop7_running_exchange (f : Flux) (k t : ℝ) (hk : Real.sin k≠0) (ht : |t|<4) :
    runningR f (Real.pi-k) (-t)=runningR f k t := by
  classical
  let δ := reciprocityPhase f
  have hδ : δ≠0 := Complex.exp_ne_zero _
  have hsin : Real.sin (Real.pi-k)≠0 := by simpa only [Real.sin_pi_sub] using hk
  have hneg : |-t|<4 := by simpa only [abs_neg] using ht
  have hzero (z : ℂ) (hz : z∈tickRoots f k t) : z≠0 := by
    intro h
    have hn := ((prop6a_simple f k t hk ht).2 z hz).1
    simp [h] at hn
  have hset : tickRoots f (Real.pi-k) (-t)=(tickRoots f k t).image (fun z => δ/z) := by
    ext z
    constructor
    · intro hz
      have hr : (tiedTick f (Real.pi-k) (-t)).charpoly.eval z=0 := by
        simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots
          (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hz
      have hf := prop7_tick_root_flip f (Real.pi-k) (-t) hsin hneg z hr
      have hm : δ/z∈tickRoots f k t := by
        simpa only [sub_sub_cancel,neg_neg,tickRoots,Multiset.mem_toFinset,
          Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hf
      refine Finset.mem_image.mpr ⟨δ/z,hm,?_⟩
      have hz0 : z≠0 := by
        intro h
        have hn := ((prop6a_simple f (Real.pi-k) (-t) hsin hneg).2 z hz).1
        simp [h] at hn
      field_simp
    · rintro hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      have hr : (tiedTick f k t).charpoly.eval w=0 := by
        simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots
          (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hw
      simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots
        (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using
        prop7_tick_root_flip f k t hk ht w hr
  have hinj : ∀ z∈tickRoots f k t, ∀ w∈tickRoots f k t, δ/z=δ/w → z=w := by
    intro z hz w hw he
    have h := congrArg (fun a : ℂ => δ/a) he
    field_simp [hδ,hzero z hz,hzero w hw] at h
    exact h
  rw [StopProofs.runningR_abs_time,StopProofs.runningR_abs_time,hset,
    Finset.sum_image hinj]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  rw [prop7_elapsed_flip f k z hk (hzero z hz)]

/-- Whole momentum turns preserve the absolute running-time sum. -/
theorem prop7_running_periodic (f : Flux) (k t : ℝ) :
    runningR f (k+2*Real.pi) t=runningR f k t := by
  simp only [runningR,tickRoots,StopProofs.tiedTick_add_turn,Real.sin_add_two_pi,
    phaseSlope,StopProofs.rapidity_add_turn]

/-- The running scan has a joint analytic extension across the zero stop. -/
theorem prop7_zero_density_analytic (f : Flux) (t : ℝ) (ht : |t|<4) :
    AnalyticAt ℝ (fun kt : ℝ × ℝ => R f kt.1 kt.2) (0,t) := by
  classical
  let E := {e : ℝ // e∈levelRoots f (t/4)}
  let I := Bool × E
  letI : Fintype E := (inferInstance : Fintype ↑(levelRoots f (t/4)))
  letI : Fintype I := inferInstanceAs (Fintype (Bool × E))
  obtain ⟨L,hD,hline,henum⟩ := prop7_zero_chart_family f t ht
  have hx : t/4∈band := by constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  have hcard : Fintype.card I=2*f.q := by simp [I,E,(prop1_simple_roots f (t/4) hx).1]
  have hinj : Function.Injective (fun i : I => (StopProofs.stopSign i.1,i.2.val/4)) := by
    intro i j h
    apply Prod.ext
    · have hsign := congrArg Prod.fst h
      cases hi : i.1 <;> cases hj : j.1 <;> first
      | rfl
      | have hh := congrArg Complex.im hsign
        norm_num [hi,hj,StopProofs.stopSign] at hh
    · apply Subtype.ext
      have he := congrArg Prod.snd h
      linarith
  have hdi : ∀ i : I, HasDerivAt (fun k => (L i).z (k,t)) ((i.2.val/4:ℝ):ℂ) 0 := by
    intro i
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using hD i
  have hi0 := StopProofs.stopped_joint_injective (fun i : I => (L i).z)
    (fun i => StopProofs.stopSign i.1) (fun i => i.2.val/4) t
    (fun i => (L i).analytic_z) hline hdi hinj
  have hi : ∀ᶠ kt : ℝ × ℝ in 𝓝 (0,t), Real.sin kt.1≠0 → Function.Injective (fun i : I => (L i).z kt) := by
    filter_upwards [hi0] with kt hkt hk
    apply hkt
    intro h
    simp [h] at hk
  apply StopProofs.charts_R_analytic f 0 t (fun i : I => StopProofs.stopSign i.1)
    (fun i => StopProofs.stopSpeed f i.2.val (StopProofs.stopSign i.1)) L
    (fun i => StopProofs.stopSpeed_ne_zero f i.2.val _ (StopProofs.stopSign_cases i.1)
      (((prop1_simple_roots f (t/4) hx).2 i.2.val i.2.property).2)) hi
    (StopProofs.joint_charts_enumerate f 0 t _ _ L hi hcard)

/-- At a running momentum, the simple-root chart family gives a joint analytic scan. -/
theorem prop7_running_density_analytic (f : Flux) (k t : ℝ) (hk : Real.sin k≠0) (ht : |t|<4) :
    AnalyticAt ℝ (fun kt : ℝ × ℝ => R f kt.1 kt.2) (k,t) := by
  classical
  let I := {z : ℂ // z∈tickRoots f k t}
  letI : Fintype I := (inferInstance : Fintype ↑(tickRoots f k t))
  have hL (i : I) := prop7_running_clock_chart f k t hk ht i.val i.property
  let L := fun i => Classical.choose (hL i)
  have hi0 := StopProofs.eventually_injective_values (fun i : I => (L i).z) (k,t)
    (fun i => (L i).analytic_z.continuousAt) (by
      intro i j hij
      apply Subtype.ext
      simpa only [StopProofs.LocalClockChart.initial_z] using hij)
  have hi : ∀ᶠ kt : ℝ × ℝ in 𝓝 (k,t), Real.sin kt.1≠0 → Function.Injective (fun i : I => (L i).z kt) :=
    hi0.mono (fun _ h _ => h)
  have hc : Fintype.card I=2*f.q := by simp [I,(prop6a_simple f k t hk ht).1]
  exact StopProofs.charts_R_analytic f k t (fun i : I => i.val)
    (fun i => elapsedSlope f k i.val) L
    (fun i => prop7_running_time_nonzero f k t hk ht i.val i.property) hi
    (StopProofs.joint_charts_enumerate f k t _ _ L hi hc)

/-- Reciprocity carries the analytic zero-stop density to the far stop. -/
theorem prop7_pi_density_analytic (f : Flux) (t : ℝ) (ht : |t|<4) :
    AnalyticAt ℝ (fun kt : ℝ × ℝ => R f kt.1 kt.2) (Real.pi,t) := by
  let F : ℝ × ℝ → ℝ := fun kt => R f (Real.pi-kt.1) (-kt.2)
  have hm : AnalyticAt ℝ (fun kt : ℝ × ℝ => (Real.pi-kt.1,-kt.2)) (Real.pi,t) :=
    (analyticAt_const.sub analyticAt_fst).prod analyticAt_snd.neg
  have hbase := prop7_zero_density_analytic f (-t) (by simpa only [abs_neg] using ht)
  have hcompose := hbase.comp_of_eq hm (by simp : (Real.pi-Real.pi,-t)=((0:ℝ),-t))
  have hF : AnalyticAt ℝ F (Real.pi,t) := by
    simpa only [Function.comp_apply,F] using! hcompose
  apply StopProofs.R_analytic_of_running f (Real.pi,t) F hF
  have hb : ∀ᶠ kt : ℝ × ℝ in 𝓝 (Real.pi,t), |kt.2|<4 :=
    ((continuous_abs.comp continuous_snd).isOpen_preimage _ isOpen_Iio).mem_nhds ht
  filter_upwards [hb] with kt ht hk
  have hs : Real.sin (Real.pi-kt.1)≠0 := by simpa only [Real.sin_pi_sub] using hk
  change runningR f kt.1 kt.2=R f (Real.pi-kt.1) (-kt.2)
  rw [R,if_neg hs]
  exact (prop7_running_exchange f kt.1 kt.2 hk ht).symm

/-- The scan is jointly real analytic at every physical momentum in the open band. -/
theorem prop7_density_analytic (f : Flux) (k t : ℝ) (ht : |t|<4) :
    AnalyticAt ℝ (fun kt : ℝ × ℝ => R f kt.1 kt.2) (k,t) := by
  have htranslate (a : ℝ) (ha : AnalyticAt ℝ (fun kt : ℝ × ℝ => R f kt.1 kt.2) (a,t))
      (n : ℤ) : AnalyticAt ℝ (fun kt : ℝ × ℝ => R f kt.1 kt.2)
        (a+(n:ℝ)*(2*Real.pi),t) := by
    let c : ℝ := (n:ℝ)*(2*Real.pi)
    let F : ℝ × ℝ → ℝ := fun kt => R f (kt.1-c) kt.2
    have hm : AnalyticAt ℝ (fun kt : ℝ × ℝ => (kt.1-c,kt.2)) (a+c,t) :=
      (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
    have hcompose := ha.comp_of_eq hm (by simp : ((a+c)-c,t)=(a,t))
    have hF : AnalyticAt ℝ F (a+c,t) := by
      simpa only [Function.comp_apply,F] using! hcompose
    apply StopProofs.R_analytic_of_running f (a+c,t) F hF
    exact Eventually.of_forall (fun kt hk => by
      have hs : Real.sin (kt.1-c)≠0 := by simpa only [c,StopProofs.sin_sub_turns] using hk
      change runningR f kt.1 kt.2=R f (kt.1-c) kt.2
      rw [R,if_neg hs]
      exact ((show Function.Periodic (fun u => runningR f u kt.2) (2*Real.pi) from
        fun u => prop7_running_periodic f u kt.2).sub_int_mul_eq n).symm)
  by_cases hk : Real.sin k≠0
  · exact prop7_running_density_analytic f k t hk ht
  · obtain ⟨n,hn|hn⟩ := StopProofs.stop_decomposition k (not_ne_iff.mp hk)
    · have hk' : k=0+(n:ℝ)*(2*Real.pi) := by simpa only [zero_add] using hn
      rw [hk']
      exact htranslate 0 (prop7_zero_density_analytic f t ht) n
    · rw [hn]
      exact htranslate Real.pi (prop7_pi_density_analytic f t ht) n

/-- Negating both controls preserves the phase gradient in §5. -/
theorem prop7_negate_phase_gradient (f : Flux) (u z : ℂ) (hz : z≠0) :
    Dtheta f (-u) (-z)=Dtheta f u z := by
  have hl := ((StopProofs.D_z_analytic f (-u) (-z) (neg_ne_zero.mpr hz)).differentiableAt.hasDerivAt).comp z
    (hasDerivAt_id z).neg
  have hr := (StopProofs.D_z_analytic f u z hz).differentiableAt.hasDerivAt
  have he := (hl.congr_of_eventuallyEq (Eventually.of_forall
    (fun w => (prop7_negate_trace f u w).symm))).unique hr
  unfold Dtheta
  linear_combination Complex.I*z*he

/-- Reflection of momentum negates signed time on the paired tick root. -/
theorem prop7_elapsed_reflection (f : Flux) (k : ℝ) (z : ℂ) (hz : z≠0) :
    elapsedSlope f (-k) (-z)= -elapsedSlope f k z := by
  have hu : (rapidity (-k):ℂ)= -(rapidity k:ℂ) := by
    simp [rapidity,neg_div,div_neg,Real.cos_neg,Real.sin_neg]
  rw [elapsedSlope,elapsedSlope,phaseSlope,phaseSlope,Real.sin_neg,hu,
    prop7_negate_phase_gradient f (rapidity k) z hz]
  ring

/-- The tied tick roots are paired by simultaneous control negation. -/
theorem prop7_tick_root_reflection (f : Flux) (k t : ℝ) (hk : Real.sin k≠0) (ht : |t|<4)
    (z : ℂ) (hz : z∈tickRoots f k t) : -z∈tickRoots f (-k) t := by
  obtain ⟨hn,hl,hg⟩ := (prop6a_simple f k t hk ht).2 z hz
  have hz0 : z≠0 := by intro h; simp [h] at hn
  have hk' : Real.sin (-k)≠0 := by simpa only [Real.sin_neg,neg_ne_zero] using hk
  have hu : (rapidity (-k):ℂ)= -(rapidity k:ℂ) := by
    simp [rapidity,neg_div,div_neg,Real.cos_neg,Real.sin_neg]
  have hr : (tiedTick f (-k) t).charpoly.eval (-z)=0 := by
    rw [prop7_tied_tick_polynomial f (-k) t hk' ht (-z) (neg_ne_zero.mpr hz0),hu,
      prop7_negate_trace,hl,sub_self,mul_zero]
  simpa only [tickRoots,Multiset.mem_toFinset,Polynomial.mem_roots
    (Matrix.charpoly_monic _).ne_zero,Polynomial.IsRoot] using hr

/-- The absolute running scan is even in momentum. -/
theorem prop7_running_even (f : Flux) (k t : ℝ) (hk : Real.sin k≠0) (ht : |t|<4) :
    runningR f (-k) t=runningR f k t := by
  classical
  have hk' : Real.sin (-k)≠0 := by simpa only [Real.sin_neg,neg_ne_zero] using hk
  have hset : tickRoots f (-k) t=(tickRoots f k t).image Neg.neg := by
    ext z
    constructor
    · intro hz
      refine Finset.mem_image.mpr ⟨-z,?_,neg_neg z⟩
      simpa only [neg_neg] using prop7_tick_root_reflection f (-k) t hk' ht z hz
    · rintro hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      exact prop7_tick_root_reflection f k t hk ht w hw
  rw [StopProofs.runningR_abs_time,StopProofs.runningR_abs_time,hset,
    Finset.sum_image (fun _ _ _ _ he => neg_injective he)]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  have hz0 : z≠0 := by
    intro h
    have hn := ((prop6a_simple f k t hk ht).2 z hz).1
    simp [h] at hn
  rw [prop7_elapsed_reflection f k z hz0,abs_neg]

/-- Analyticity extends the physical scan symmetries through all momentum stops. -/
theorem prop7_density_symmetries (f : Flux) (t : ℝ) (ht : |t|<4) :
    (∀ k, R f (k+2*Real.pi) t=R f k t) ∧
    (∀ k, R f (-k) t=R f k t) ∧
    (∀ k, R f (Real.pi-k) t=R f k (-t)) := by
  have hc (m : ℝ → ℝ) (k v : ℝ) (hv : |v|<4) (hm : ContinuousAt m k) :
      ContinuousAt (fun u => R f (m u) v) k := by
    have hline : ContinuousAt (fun u : ℝ => (m u,v)) k := hm.prodMk continuousAt_const
    have hcompose := (prop7_density_analytic f (m k) v hv).continuousAt.comp_of_eq hline rfl
    simpa only [Function.comp_apply] using! hcompose
  refine ⟨?_,?_,?_⟩
  · intro k
    apply (StopProofs.continuous_germ_of_punctured (fun u => R f (u+2*Real.pi) t)
      (fun u => R f u t) k (hc (fun u => u+2*Real.pi) k t ht (continuousAt_id.add_const _))
      (hc id k t ht continuousAt_id) ?_).self_of_nhds
    filter_upwards [StopProofs.running_punctured k] with u hu
    have hs : Real.sin (u+2*Real.pi)≠0 := by simpa only [Real.sin_add_two_pi] using hu
    rw [R,if_neg hs,R,if_neg hu,prop7_running_periodic]
  · intro k
    apply (StopProofs.continuous_germ_of_punctured (fun u => R f (-u) t)
      (fun u => R f u t) k (hc (fun u => -u) k t ht continuousAt_id.neg)
      (hc id k t ht continuousAt_id) ?_).self_of_nhds
    filter_upwards [StopProofs.running_punctured k] with u hu
    have hs : Real.sin (-u)≠0 := by simpa only [Real.sin_neg,neg_ne_zero] using hu
    rw [R,if_neg hs,R,if_neg hu,prop7_running_even f u t hu ht]
  · intro k
    have hneg : |-t|<4 := by simpa only [abs_neg] using ht
    apply (StopProofs.continuous_germ_of_punctured (fun u => R f (Real.pi-u) t)
      (fun u => R f u (-t)) k (hc (fun u => Real.pi-u) k t ht (continuousAt_const.sub continuousAt_id))
      (hc id k (-t) hneg continuousAt_id) ?_).self_of_nhds
    filter_upwards [StopProofs.running_punctured k] with u hu
    have hs : Real.sin (Real.pi-u)≠0 := by simpa only [Real.sin_pi_sub] using hu
    rw [R,if_neg hs,R,if_neg hu]
    simpa only [neg_neg] using prop7_running_exchange f u (-t) hu hneg

structure StopMeasurements : Prop where
  zero : ∀ f x, x ∈ band → R f 0 (4*x) = g f x
  pi : ∀ f x, x ∈ band → R f Real.pi (4*x) = g f (-x)
  analytic : ∀ f k t, |t| < 4 → AnalyticAt ℝ (fun kt : ℝ × ℝ => R f kt.1 kt.2) (k,t)
  periodic : ∀ f k t, |t| < 4 → R f (k+2*Real.pi) t = R f k t
  even_k : ∀ f k t, |t| < 4 → R f (-k) t = R f k t
  exchange : ∀ f k t, |t| < 4 → R f (Real.pi-k) t = R f k (-t)
  inversion : ∀ f t, |t| < 4 →
    Summable (fun ℓ : ℕ => B f (ℓ+1 : ℕ) t) ∧
    (R f 0 t : ℂ) = B f 0 t + 2*∑' ℓ : ℕ, B f (ℓ+1 : ℕ) t
  real_layers : ∀ f ℓ t, |t| < 4 → (B f ℓ t).im = 0

/-- The regular even scan has an absolutely convergent physical Fourier series at zero. -/
theorem prop7_fourier_inversion (f : Flux) (t : ℝ) (ht : |t|<4) :
    Summable (fun ℓ : ℕ => B f (ℓ+1:ℕ) t) ∧
      (R f 0 t:ℂ)=B f 0 t+2*∑' ℓ : ℕ, B f (ℓ+1:ℕ) t := by
  have ha (k : ℝ) : AnalyticAt ℝ (fun u : ℝ => R f u t) k := by
    have hline : AnalyticAt ℝ (fun u : ℝ => (u,t)) k := analyticAt_id.prod analyticAt_const
    have hcomp := (prop7_density_analytic f k t ht).comp_of_eq hline rfl
    simpa only [Function.comp_apply] using! hcomp
  have hcomplex (k : ℝ) : AnalyticAt ℝ (fun u : ℝ => (R f u t:ℂ)) k :=
    (Complex.ofRealCLM.analyticAt _).comp (ha k)
  have hp : Function.Periodic (fun u : ℝ => (R f u t:ℂ)) (2*Real.pi) :=
    fun u => congrArg Complex.ofReal ((prop7_density_symmetries f t ht).1 u)
  have he : ∀ u : ℝ, (R f (-u) t:ℂ)=(R f u t:ℂ) :=
    fun u => congrArg Complex.ofReal ((prop7_density_symmetries f t ht).2.1 u)
  simpa only [StopProofs.clockCoeff,B] using
    StopProofs.clock_even_inversion (fun u => (R f u t:ℂ)) hcomplex hp he

/-- Reality and momentum reflection make every physical layer coefficient real. -/
theorem prop7_fourier_real (f : Flux) (ℓ : ℤ) (t : ℝ) (ht : |t|<4) : (B f ℓ t).im=0 := by
  have hp : Function.Periodic (fun u => R f u t) (2*Real.pi) :=
    (prop7_density_symmetries f t ht).1
  have he : ∀ u, R f (-u) t=R f u t := (prop7_density_symmetries f t ht).2.1
  simpa only [StopProofs.clockCoeff,B] using
    StopProofs.clock_coeff_real (fun u => R f u t) hp he ℓ

theorem prop7 : StopMeasurements := by
  refine ⟨prop3,?_,prop7_density_analytic,?_,?_,?_,prop7_fourier_inversion,prop7_fourier_real⟩
  · intro f x hx
    have ht : |4*x|<4 := by rw [abs_lt]; constructor <;> linarith [hx.1,hx.2]
    have hs := (prop7_density_symmetries f (4*x) ht).2.2 0
    have hneg : -x∈band := by constructor <;> linarith [hx.1,hx.2]
    rw [sub_zero,show -(4*x)=4*(-x) by ring] at hs
    exact hs.trans (prop3 f (-x) hneg)
  · intro f k t ht
    exact (prop7_density_symmetries f t ht).1 k
  · intro f k t ht
    exact (prop7_density_symmetries f t ht).2.1 k
  · intro f k t ht
    exact (prop7_density_symmetries f t ht).2.2 k

end HarperSquare
