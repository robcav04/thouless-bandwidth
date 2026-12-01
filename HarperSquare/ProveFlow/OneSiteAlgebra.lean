import HarperSquare.ProveFlow.RealClock

/-! Lemma 6.4(ii), the one-site real oval in its regular momentum coordinate
w=(u-i)/(u+i). These are the Hamilton equations and level equation from the
printed quartic/elapsed-time calculation, expressed across both momentum stops. -/
noncomputable section
open scoped ComplexConjugate Topology
namespace HarperSquare.ProveFlow

theorem multiplier_hasDerivAt (u : ℂ) (hu : u ≠ -Complex.I) :
    HasDerivAt layerMultiplier (2*Complex.I/(u+Complex.I)^2) u := by
  have hup : u+Complex.I ≠ 0 := by intro h; apply hu; linear_combination h
  change HasDerivAt (fun v : ℂ => (v-Complex.I)/(v+Complex.I)) _ u
  convert ((hasDerivAt_id u).sub_const Complex.I).div
    ((hasDerivAt_id u).add_const Complex.I) hup using 1 <;> (try rfl)
  simp only [id_eq,one_mul,mul_one]
  field_simp [hup]
  ring

theorem one_site_Dz (f : Flux) (hf : f.q = 1) (u z : ℂ) (hz : z ≠ 0) :
    deriv (D f u) z = r u*(1-z⁻¹^2) := by
  have he : D f u = fun z => r u*(z+z⁻¹) :=
    funext fun z => StopProofs.one_site_D f hf u z
  rw [he]
  have hd := ((hasDerivAt_id z).add ((hasDerivAt_id z).inv hz)).const_mul (r u)
  change HasDerivAt (fun v : ℂ => r u*(v+v⁻¹)) (r u*(1 + -1/z^2)) z at hd
  rw [hd.deriv]
  field_simp
  ring

theorem one_site_Du (f : Flux) (hf : f.q = 1) (u z : ℂ) (hu : u ≠ 0) :
    deriv (fun u => D f u z) u = (1-u⁻¹^2)*(z+z⁻¹) := by
  have he : (fun u => D f u z) = fun u => (u+u⁻¹)*(z+z⁻¹) :=
    funext fun u => StopProofs.one_site_D f hf u z
  rw [he]
  have hd := ((hasDerivAt_id u).add ((hasDerivAt_id u).inv hu)).mul_const (z+z⁻¹)
  change HasDerivAt (fun v : ℂ => (v+v⁻¹)*(z+z⁻¹)) ((1 + -1/u^2)*(z+z⁻¹)) u at hd
  rw [hd.deriv]
  field_simp
  ring

theorem multiplier_injective (u v : ℂ) (hu : u ≠ -Complex.I) (hv : v ≠ -Complex.I)
    (h : layerMultiplier u = layerMultiplier v) : u = v := by
  have hup : u+Complex.I ≠ 0 := by intro h; apply hu; linear_combination h
  have hvp : v+Complex.I ≠ 0 := by intro h; apply hv; linear_combination h
  have hc := (div_eq_div_iff hup hvp).mp h
  have hp : (2*Complex.I)*(u-v) = 0 := by linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero))

/-- The two physical one-site roots, as in Example 3.3. -/
theorem quadratic_real_root_coordinates (a : ℝ) (ha : |a| < 1) (z : ℂ)
    (hq : z^2-2*(a:ℂ)*z+1 = 0) : z.re = a ∧ z.im^2 = 1-a^2 := by
  have hre := congrArg Complex.re hq
  have him := congrArg Complex.im hq
  simp [Complex.mul_re,Complex.mul_im,pow_two] at hre him
  have ha2 : a^2 < 1 := (sq_lt_one_iff_abs_lt_one a).mpr ha
  have hzim : z.im ≠ 0 := by
    intro hz
    rw [hz] at hre
    nlinarith [sq_nonneg (z.re-a)]
  have he : z.re = a := by
    have hp : (z.re-a)*z.im = 0 := by nlinarith [him]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hzim)
  refine ⟨he,?_⟩
  rw [he] at hre
  nlinarith

theorem one_site_wz_algebra (x : ℝ) (u z : ℂ)
    (hu : u ≠ 0) (hz : z ≠ 0) (hup : u ≠ -Complex.I) (hum : u ≠ Complex.I)
    (hlevel : r u*(z+z⁻¹) = (4*x:ℂ)) :
    z^2+1+Complex.I*(x:ℂ)*z*((layerMultiplier u)⁻¹-layerMultiplier u) = 0 ∧
    (2*Complex.I/(u+Complex.I)^2)*(Complex.I/4*(u^2+1)*(z-z⁻¹)) =
      (oneSiteWZVelocity x (layerMultiplier u,z)).1 ∧
    -Complex.I/4*(u-u⁻¹)*(z^2+1) =
      (oneSiteWZVelocity x (layerMultiplier u,z)).2 := by
  have huplus : u+Complex.I ≠ 0 := by intro h; apply hup; linear_combination h
  have huminus : u-Complex.I ≠ 0 := sub_ne_zero.mpr hum
  have hx : (x:ℂ) = r u*(z+z⁻¹)/4 := by
    apply (eq_div_iff (by norm_num : (4:ℂ) ≠ 0)).mpr
    linear_combination -hlevel
  refine ⟨?_,?_,?_⟩
  · rw [hx]
    simp only [layerMultiplier,r]
    field_simp [hu,hz,huplus,huminus]
    ring_nf
    simp [Complex.I_sq,pow_succ]
    <;> ring
  · simp only [oneSiteWZVelocity,layerMultiplier]
    field_simp [hu,hz,huplus,huminus]
    ring_nf
    simp [Complex.I_sq,pow_succ]
    <;> ring
  · simp only [oneSiteWZVelocity]
    rw [hx]
    simp only [layerMultiplier,r]
    field_simp [hu,hz,huplus,huminus]
    ring_nf
    simp [Complex.I_sq,pow_succ]
    <;> ring

end HarperSquare.ProveFlow
