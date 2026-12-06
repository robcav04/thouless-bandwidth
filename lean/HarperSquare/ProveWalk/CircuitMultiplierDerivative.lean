import HarperSquare.ProveWalk.CircuitPhysicalReal
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Proposition 7.3 Step 3: differentiate w=e^(-ik)
along the actual physical speed integral. The complex derivative is
-i*w/c, where c is the signed elapsed time per unit momentum. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma circuit_multiplier_derivative_zero {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (hx : |x| < 1) (m : Fin (2*f.q)) (a : ℝ) (hka : Real.sin a ≠ 0)
    (Γ : Preprint.CompleteLevelOrbit f x) (hua : AnalyticAt ℂ Γ.u 0) (hza : AnalyticAt ℂ Γ.z 0)
    (hinit : (Γ.u 0,Γ.z 0) = ((rapidity a:ℂ),C.z m a)) :
    HasDerivAt Γ.w (-Complex.I*Γ.w 0/(C.speed m a:ℂ)) 0 := by
  have hwa : AnalyticAt ℂ Γ.w 0 := by
    simpa only [Complex.ofReal_zero] using (circuit_real_physical C hx m a hka Γ hua hza hinit 0).2.2.1
  obtain ⟨hzEq,hwEq⟩ := circuit_elapsed_coordinates C hx m a hka Γ hua hza hinit
  have hc : Continuous (C.speed m) := continuous_iff_continuousAt.mpr
    (fun k => (C.charts m k).2.1.continuousAt)
  have hτ : HasDerivAt (fun k : ℝ => (elapsedPrimitive (C.speed m) a k:ℂ)) (C.speed m a:ℂ) a :=
    (elapsed_primitive_derivative (C.speed m) hc a a).ofReal_comp
  have hτ0 : (elapsedPrimitive (C.speed m) a a:ℂ) = 0 := by simp [elapsedPrimitive]
  have hd := hwa.differentiableAt.hasDerivAt
  have hd' : HasDerivAt Γ.w (deriv Γ.w 0) (elapsedPrimitive (C.speed m) a a:ℂ) := by rw [hτ0]; exact hd
  have hcomp := hd'.scomp a hτ
  have hphase : HasDerivAt (fun k : ℝ => phase (-k)) (-Complex.I*phase (-a)) a := by
    have hph := (RowProofs.phase_hasDerivAt (-a)).scomp a (hasDerivAt_id a).neg
    simpa only [Function.comp_def,id_eq,neg_smul,one_smul,neg_mul,mul_comm] using! hph
  have he : (C.speed m a:ℂ) • deriv Γ.w 0 = -Complex.I*phase (-a) := by
    change HasDerivAt (fun k : ℝ => Γ.w (elapsedPrimitive (C.speed m) a k)) _ a at hcomp
    rw [hwEq] at hcomp
    exact hcomp.unique hphase
  have hw0 : Γ.w 0 = phase (-a) := by
    simpa only [elapsedPrimitive,intervalIntegral.integral_same,Complex.ofReal_zero] using congrFun hwEq a
  have hcn : (C.speed m a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (C.charts m a).2.2.2.1
  have hderiv : deriv Γ.w 0 = -Complex.I*Γ.w 0/(C.speed m a:ℂ) := by
    apply (eq_div_iff hcn).mpr
    rw [hw0]
    simpa only [smul_eq_mul,mul_comm] using he
  rw [← hderiv]
  exact hd

end HarperSquare.ProveWalk
