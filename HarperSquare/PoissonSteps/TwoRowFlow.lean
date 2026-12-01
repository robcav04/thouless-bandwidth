import HarperSquare.PreprintFlow
import HarperSquare.ExampleProofs.Meromorphic
import HarperSquare.ProveWalk.MeromorphicGermBridge

/-! Example 7.4: rational Hamiltonian differentiation on the actual
two-row level. Parameters allow its use before the example's constants. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped Topology
namespace HarperSquare.PoissonSteps
open Preprint

def twoUVelocity (u z : ℂ) : ℂ := Complex.I/4*u*(u+u⁻¹)^2*(z^2-z⁻¹^2)
def twoZVelocity (u z : ℂ) : ℂ :=
  -Complex.I/8*u*z*(2*(u+u⁻¹)*(1-u⁻¹^2)*(z^2+z⁻¹^2)+4*u+4*u⁻¹^3)

variable {f : Flux} (hq : f.q=2)
    (hD : ∀ u z : ℂ, D f u z=(u+u⁻¹)^2*(z^2+z⁻¹^2)+2*(u^2-u⁻¹^2))
include hq hD

theorem two_velocity (u z : ℂ) (hu : u ≠ 0) (hz : z ≠ 0) :
    flowVelocity f (u,z) = (twoUVelocity u z,twoZVelocity u z) := by
  have hDz : HasDerivAt (D f u)
      ((u+u⁻¹)^2*(2*z-2*z⁻¹^3)) z := by
    rw [show D f u = fun z => (u+u⁻¹)^2*(z^2+z⁻¹^2)+2*(u^2-u⁻¹^2) from funext (hD u)]
    convert! ((((hasDerivAt_id z).pow 2).add (((hasDerivAt_id z).inv hz).pow 2)).const_mul
      ((u+u⁻¹)^2)).add_const (2*(u^2-u⁻¹^2)) using 1
    simp only [Pi.add_apply,Pi.inv_apply,id_eq,Nat.reduceSub,pow_one]
    field_simp [hz]; ring
  have hDu : HasDerivAt (fun v => D f v z)
      (2*(u+u⁻¹)*(1-u⁻¹^2)*(z^2+z⁻¹^2)+4*u+4*u⁻¹^3) u := by
    have he : (fun v => D f v z) =
        fun v => (v+v⁻¹)^2*(z^2+z⁻¹^2)+2*(v^2-v⁻¹^2) :=
      funext fun v => hD v z
    rw [he]
    convert! (((((hasDerivAt_id u).add ((hasDerivAt_id u).inv hu)).pow 2).mul_const
      (z^2+z⁻¹^2)).add ((((hasDerivAt_id u).pow 2).sub
        (((hasDerivAt_id u).inv hu).pow 2)).const_mul 2)) using 1
    simp only [Pi.add_apply,Pi.inv_apply,id_eq]
    field_simp [hu,hz]
    ring_nf
    field_simp [hu,hz]
    <;> ring
  have hqc : (f.q:ℂ)=2 := by rw [hq]; norm_num
  apply Prod.ext
  · change Complex.I/(4*(f.q:ℂ))*u*z*deriv (D f u) z = twoUVelocity u z
    rw [hqc,hDz.deriv]
    dsimp [twoUVelocity]
    field_simp [hu,hz] <;> ring
  · change -Complex.I/(4*(f.q:ℂ))*u*z*deriv (fun u => D f u z) u = twoZVelocity u z
    rw [hqc]
    norm_num only [show (4:ℂ)*2=8 by norm_num]
    rw [hDu.deriv]
    rfl

theorem two_energy_algebra (u z x : ℂ) (hu : u ≠ 0) (hz : z ≠ 0)
    (he : D f u z = 4*x) :
    twoUVelocity u z ^ 2 = (1+x)*u^4+(2-x^2)*u^2+1-x := by
  have hx : x = D f u z/4 := by linear_combination -he/4
  rw [hx,hD]
  dsimp [twoUVelocity,r]
  field_simp [hu,hz]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem two_acceleration_algebra (u z x : ℂ) (hu : u ≠ 0) (hz : z ≠ 0)
    (he : D f u z = 4*x) :
    Complex.I/4 *
      ((twoUVelocity u z*(u+u⁻¹)^2 +
        u*(2*(u+u⁻¹)*(1-u⁻¹^2)*twoUVelocity u z))*(z^2-z⁻¹^2) +
        u*(u+u⁻¹)^2*((2*z+2*z⁻¹^3)*twoZVelocity u z)) =
      2*(1+x)*u^3+(2-x^2)*u := by
  have hx : x = D f u z/4 := by linear_combination -he/4
  rw [hx,hD]
  dsimp [twoUVelocity,twoZVelocity,r]
  field_simp [hu,hz]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem two_orbit_acceleration (x : ℝ) (Γ : CompleteLevelOrbit f x)
    (t : ℂ) (hu : Γ.u t ≠ 0) (hz : Γ.z t ≠ 0)
    (hau : AnalyticAt ℂ Γ.u t) (haz : AnalyticAt ℂ Γ.z t) :
    deriv (deriv Γ.u) t = 2*(1+(x:ℂ))*Γ.u t^3+(2-(x:ℂ)^2)*Γ.u t := by
  have hΓ := Γ.equation t hu hz hau haz
  rw [two_velocity hq hD _ _ hu hz] at hΓ
  have hdU := hΓ.2.1
  have hdZ := hΓ.2.2
  have hdu : deriv Γ.u =ᶠ[𝓝 t] (fun v => twoUVelocity (Γ.u v) (Γ.z v)) := by
    filter_upwards [hau.eventually_analyticAt,haz.eventually_analyticAt,
      hau.continuousAt.eventually_ne hu,haz.continuousAt.eventually_ne hz] with v hvu hvz hnu hnz
    have hv := (Γ.equation v hnu hnz hvu hvz).2.1
    simpa only [two_velocity hq hD _ _ hnu hnz] using hv.deriv
  have hdiu := hdU.inv hu
  have hdiz := hdZ.inv hz
  have hd := (((hdU.mul ((hdU.add hdiu).pow 2)).mul
    ((hdZ.pow 2).sub (hdiz.pow 2))).const_mul (Complex.I/4))
  rw [hdu.deriv_eq]
  have hd' : HasDerivAt (fun v => twoUVelocity (Γ.u v) (Γ.z v))
      (Complex.I/4 *
      ((twoUVelocity (Γ.u t) (Γ.z t)*(Γ.u t+(Γ.u t)⁻¹)^2 +
        Γ.u t*(2*(Γ.u t+(Γ.u t)⁻¹)*(1-(Γ.u t)⁻¹^2)*twoUVelocity (Γ.u t) (Γ.z t))) *
          (Γ.z t^2-(Γ.z t)⁻¹^2) +
        Γ.u t*(Γ.u t+(Γ.u t)⁻¹)^2*((2*Γ.z t+2*(Γ.z t)⁻¹^3)*twoZVelocity (Γ.u t) (Γ.z t)))) t := by
    convert! hd using 1
    · funext v; dsimp [twoUVelocity]; ring
    · simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.inv_apply,
        Prod.fst,Prod.snd,Nat.cast_ofNat,Nat.reduceSub,pow_one]
      field_simp [hu,hz]
      ring_nf
  rw [hd'.deriv]
  exact two_acceleration_algebra hq hD _ _ _ hu hz hΓ.1


end HarperSquare.PoissonSteps
