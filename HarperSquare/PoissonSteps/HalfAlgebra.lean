import HarperSquare.Examples
import HarperSquare.PreprintFlow

/-! Example 7.4: the continued half-flux tick quartic and its Hamiltonian
derivatives. These are rational identities on the actual level curve. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped Topology
namespace HarperSquare.PoissonSteps
open Preprint

def halfUVelocity (u z : ℂ) : ℂ := Complex.I/4*u*(u+u⁻¹)^2*(z^2-z⁻¹^2)
def halfZVelocity (u z : ℂ) : ℂ :=
  -Complex.I/8*u*z*(2*(u+u⁻¹)*(1-u⁻¹^2)*(z^2+z⁻¹^2)+4*u+4*u⁻¹^3)

theorem half_velocity (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    flowVelocity halfFlux (u,z) = (halfUVelocity u z,halfZVelocity u z) := by
  have hzu := prop5a_phase_derivative u z hz
  have hDu : HasDerivAt (fun v => D halfFlux v z)
      (2*(u+u⁻¹)*(1-u⁻¹^2)*(z^2+z⁻¹^2)+4*u+4*u⁻¹^3) u := by
    have he : (fun v => D halfFlux v z) =
        fun v => (v+v⁻¹)^2*(z^2+z⁻¹^2)+2*(v^2-v⁻¹^2) :=
      funext fun v => prop5a_cleared_trace v z
    rw [he]
    convert! (((((hasDerivAt_id u).add ((hasDerivAt_id u).inv hu)).pow 2).mul_const
      (z^2+z⁻¹^2)).add ((((hasDerivAt_id u).pow 2).sub
        (((hasDerivAt_id u).inv hu).pow 2)).const_mul 2)) using 1
    simp only [Pi.add_apply,Pi.inv_apply,id_eq]
    field_simp [hu,hz]
    ring_nf
    field_simp [hu,hz]
    <;> ring
  have hq : (halfFlux.q:ℂ)=2 := by norm_num [halfFlux]
  apply Prod.ext
  · change Complex.I/(4*(halfFlux.q:ℂ))*u*z*deriv (D halfFlux u) z = halfUVelocity u z
    change Complex.I*z*deriv (D halfFlux u) z = _ at hzu
    rw [hq]
    norm_num only [show (4:ℂ)*2=8 by norm_num]
    dsimp [halfUVelocity]
    change Complex.I*z*deriv (D halfFlux u) z = 2*Complex.I*(u+u⁻¹)^2*(z^2-z⁻¹^2) at hzu
    linear_combination u/8*hzu
  · change -Complex.I/(4*(halfFlux.q:ℂ))*u*z*deriv (fun u => D halfFlux u z) u = halfZVelocity u z
    rw [hq]
    norm_num only [show (4:ℂ)*2=8 by norm_num]
    rw [hDu.deriv]
    rfl

theorem half_turning_point (x : ℝ) (hx : |x| < 1) :
    let s : ℂ := Real.sqrt (1+x)
    D halfFlux (Complex.I/s) Complex.I = (4*x:ℂ) ∧
      flowVelocity halfFlux (Complex.I/s,Complex.I) = (0,-(1+x:ℂ)) := by
  dsimp only
  have hs : (Real.sqrt (1+x):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hx).1])).ne'
  have hs2 : (Real.sqrt (1+x):ℂ)^2 = 1+(x:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1+x by linarith [(abs_lt.mp hx).1])
  have hu := div_ne_zero Complex.I_ne_zero hs
  rw [prop5a_cleared_trace,half_velocity _ _ hu Complex.I_ne_zero]
  dsimp [r,halfUVelocity,halfZVelocity]
  simp only [Complex.inv_I,inv_div,mul_inv_rev,Complex.I_sq,neg_sq]
  constructor
  · field_simp [hs]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination -4*(Real.sqrt (1+x):ℂ)^2*hs2
  · apply Prod.ext
    · simp [Complex.I_sq]
    · dsimp only
      field_simp [hs]
      ring_nf
      try simp only [Complex.I_sq]
      try ring_nf
      linear_combination -8*(Real.sqrt (1+x):ℂ)^2*hs2

/-- Example 7.4, final paragraph: the continued quartic at A=1/sqrt(1+x)
has exactly the two turning values z=±i. -/
theorem half_turning_roots (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) (z : ℂ) (hz : z≠0)
    (he : D halfFlux (Complex.I/(Real.sqrt (1+x):ℂ)) z=(4*x:ℂ)) :
    z=Complex.I ∨ z= -Complex.I := by
  let s : ℂ := Real.sqrt (1+x)
  let u : ℂ := Complex.I/s
  have hs : s≠0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hx.2).1])).ne'
  have hs2 : s^2=1+(x:ℂ) := by
    dsimp [s]
    exact_mod_cast Real.sq_sqrt (show 0≤1+x by linarith [(abs_lt.mp hx.2).1])
  have hr : r u≠0 := by
    intro hr
    have hh : 1-s^2=0 := by
      dsimp [r,u] at hr
      simp only [inv_div,Complex.inv_I] at hr
      field_simp [hs] at hr
      simp only [Complex.I_sq,mul_zero] at hr
      linear_combination -hr
    have hx0 : (x:ℂ)=0 := by linear_combination -hs2-hh
    exact (abs_pos.mp hx.1) (Complex.ofReal_injective hx0)
  have ht := (half_turning_point x hx.2).1
  rw [prop5a_cleared_trace] at he ht
  simp only [Complex.inv_I,Complex.I_sq,neg_sq] at ht
  have hsum : z^2+z⁻¹^2+2=0 := by
    apply (mul_eq_zero.mp (show r u^2*(z^2+z⁻¹^2+2)=0 by
      change r (Complex.I/s)^2*(z^2+z⁻¹^2+2)=0
      linear_combination he-ht)).resolve_left (pow_ne_zero 2 hr)
  have hpol : (z^2+1)^2=0 := by
    field_simp [hz] at hsum
    linear_combination hsum
  have hz2 : z^2=Complex.I^2 := by
    rw [Complex.I_sq]
    exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hpol)
  exact eq_or_eq_neg_of_sq_eq_sq z Complex.I hz2

end HarperSquare.PoissonSteps
