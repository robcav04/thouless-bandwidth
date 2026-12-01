import HarperSquare.BlockSteps.DirectChambers
import HarperSquare.EnergyBloch
import HarperSquare.EnergyAlgebra
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import HarperSquare.EnergyPeriodic.Fibre
import HarperSquare.Foundations.Operator
import HarperSquare.EnergyPeriodic.PeriodicSpectrum
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import HarperSquare.EnergyPeriodic.FibreCharacteristic
import HarperSquare.EnergyPeriodic.Chambers
import HarperSquare.EnergyPeriodic.ChordLength

noncomputable section
open scoped ComplexConjugate
open Matrix Polynomial
namespace HarperSquare

theorem chambers_large_period (f : Flux) (hq : 3 ≤ f.q) (a b E : ℝ) :
    (Hblock f a b).charpoly.eval (E:ℂ) =
      (((P f).eval E:ℝ):ℂ)-phase a-(phase a)⁻¹-
        phase ((f.q:ℝ)*b)-(phase ((f.q:ℝ)*b))⁻¹ := by
  -- Proposition 2.1, first two paragraphs: expand the two elementary
  -- twists directly, filter windings by U,V conjugation, compute the four
  -- signed straight cycles, and identify P by the printed cyclic cut model.
  exact BlockSteps.chambers_direct f a b E

/-- The coincident matrix entries at periods one and two are expanded separately. -/
theorem chambers_small_period (f : Flux) (hq : f.q ≤ 2) (a b E : ℝ) :
    (Hblock f a b).charpoly.eval (E:ℂ) =
      (((P f).eval E:ℝ):ℂ)-phase a-(phase a)⁻¹-
        phase ((f.q:ℝ)*b)-(phase ((f.q:ℝ)*b))⁻¹ := by
  cases f with
  | mk p q hpos hred hlt =>
    simp only at hq
    interval_cases q
    · have hp : p=0 := by omega
      subst p
      simp [P, eval_charpoly, scalar_apply, Matrix.det_unique, Hblock, blockU,
        blockV, openPath, frequency, Complex.star_def, phase_conj]
      ring
    · interval_cases p
      · norm_num at hred
      · let f : Flux := ⟨1,2,hpos,hred,hlt⟩
        change (Hblock f a b).charpoly.eval (E:ℂ) =
          (((P f).eval E:ℝ):ℂ)-phase a-(phase a)⁻¹-
            phase (2*b)-(phase (2*b))⁻¹
        have hw : omega f = -1 := by
          unfold omega phase frequency f
          convert Complex.exp_pi_mul_I using 1 <;> push_cast <;> ring
        have hch : chord f 1=2 := by norm_num [chord, hw]
        have hp : (P f).eval E=E^2-4 := by
          rw [P, eval_charpoly]
          simp [openPath, Matrix.det_fin_two, scalar_apply, hch, f]
          ring
        have hang : 2*Real.pi*((1:ℝ)/2)=Real.pi := by ring
        have hnb : phase (Real.pi+b) = -phase b := by
          unfold phase
          rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
          ring
        have hdb : phase (2*b) = phase b^2 := by
          unfold phase
          rw [← Complex.exp_nat_mul]
          congr 1
          push_cast
          ring
        have ha : phase a ≠ 0 := Complex.exp_ne_zero _
        have hb : phase b ≠ 0 := Complex.exp_ne_zero _
        rw [hp]
        simp [eval_charpoly, Matrix.det_fin_two, scalar_apply, Hblock, blockU, blockV,
          frequency, f, hang, hnb, hdb, Complex.star_def, phase_conj]
        ring_nf
        simp only [hnb, inv_neg]
        field_simp [ha,hb]
        <;> ring

theorem energy_chambers (f : Flux) (a b E : ℝ) :
    (Hblock f a b).charpoly.eval (E:ℂ) =
      (((P f).eval E:ℝ):ℂ)-phase a-(phase a)⁻¹-
        phase ((f.q:ℝ)*b)-(phase ((f.q:ℝ)*b))⁻¹ := by
  by_cases hq : f.q ≤ 2
  · exact chambers_small_period f hq a b E
  · exact chambers_large_period f (by omega) a b E

end HarperSquare
