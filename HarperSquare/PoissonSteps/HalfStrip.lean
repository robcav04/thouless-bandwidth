import HarperSquare.PoissonSteps.HalfOrbit

/-! Example 7.4, last paragraph: imaginary descent of the actual orbit,
physical-line propagation, and exclusion of every nearer physical line. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set
open scoped Topology ComplexConjugate
namespace HarperSquare.PoissonSteps
open Preprint

theorem complementary_modulus (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) :
    |Real.sqrt (1-x^2)|<1 ∧ 0<Kperp x := by
  have hm : |Real.sqrt (1-x^2)|<1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr
    nlinarith [sq_pos_of_ne_zero (abs_pos.mp hx.1)]
  exact ⟨hm,(prop5d_complementary_quarter _ hm).1⟩

theorem complementary_sine_positive (x d : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (hd : 0<d) (hK : d≤Kperp x) :
    0<Real.sin (oneSiteAngle (Real.sqrt (1-x^2)) d) := by
  have hm := (complementary_modulus x hx).1
  by_cases he : d=Kperp x
  · rw [he]
    change 0<Real.sin (oneSiteAngle (Real.sqrt (1-x^2)) (K (Real.sqrt (1-x^2))))
    rw [(prop5d_complementary_quarter _ hm).2,Real.sin_pi_div_two]
    norm_num
  · have ha := prop5d_angle_quarter_interval _ (abs_lt.mp hm) d ⟨hd,lt_of_le_of_ne hK he⟩
    exact Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,Real.pi_pos])

theorem HalfTurningOrbit.vertical {x : ℝ} (O : HalfTurningOrbit x) (hx : 0 < |x| ∧ |x| < 1) :
    ∀ d : ℝ, AnalyticAt ℂ (ExampleProofs.normalizedInverse O.c) (Complex.I*Kperp x-Complex.I*d) ∧
      ExampleProofs.normalizedInverse O.c (Complex.I*Kperp x-Complex.I*d)=
        -Complex.I*(Real.sin (oneSiteAngle (Real.sqrt (1-x^2)) d):ℂ) := by
  have hc := O.scalar_data hx.2
  have hH := reciprocal_scalar_equation x O.c hc.1.meromorphicOn hc.2.1 hc.2.2.1
    hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2
  exact vertical_reciprocal_line x hx _ (ExampleProofs.normalizedInverse_normal O.c)
    hH.2 hH.1.1 hH.1.2.1 hH.1.2.2

theorem HalfTurningOrbit.vertical_disk {x : ℝ} (O : HalfTurningOrbit x)
    (hx : 0 < |x| ∧ |x| < 1) (d : ℝ) (hd : 0<d) (hK : d≤Kperp x) :
    AnalyticAt ℂ O.orbit.w (Complex.I*Kperp x-Complex.I*d) ∧
      ‖O.orbit.w (Complex.I*Kperp x-Complex.I*d)‖<1 := by
  let s := Real.sqrt (1+x)
  let a := Real.sin (oneSiteAngle (Real.sqrt (1-x^2)) d)
  have hs : 0<s := Real.sqrt_pos.mpr (by linarith [(abs_lt.mp hx.2).1])
  have ha : 0<a := complementary_sine_positive x d hx hd hK
  have h := O.vertical hx d
  have hden : 1+Complex.I*(s:ℂ)*ExampleProofs.normalizedInverse O.c (Complex.I*Kperp x-Complex.I*d) ≠ 0 := by
    rw [h.2]
    have he : (1:ℂ)+Complex.I*(s:ℂ)*(-Complex.I*(a:ℂ))=((1+s*a:ℝ):ℂ) := by
      push_cast; ring_nf; simp [Complex.I_sq]
    rw [he]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hw := O.multiplier_reciprocal hx.2 _ h.1 hden
  refine ⟨hw.1,?_⟩
  rw [hw.2,h.2]
  have he : ((1:ℂ)-Complex.I*(s:ℂ)*(-Complex.I*(a:ℂ)))/
      (1+Complex.I*(s:ℂ)*(-Complex.I*(a:ℂ)))=(((1-s*a)/(1+s*a):ℝ):ℂ) := by
    push_cast
    congr 1 <;> ring_nf <;> simp [Complex.I_sq]
    <;> ring
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_lt]
  have hp : 0<1+s*a := by positivity
  constructor
  · apply (lt_div_iff₀ hp).mpr; nlinarith [mul_pos hs ha]
  · apply (div_lt_iff₀ hp).mpr; nlinarith [mul_pos hs ha]

theorem HalfTurningOrbit.physical_pole {x : ℝ} (O : HalfTurningOrbit x)
    (hx : 0 < |x| ∧ |x| < 1) :
    AnalyticAt ℂ O.orbit.w (Complex.I*Kperp x) ∧ O.orbit.w (Complex.I*Kperp x)=1 := by
  have h := O.vertical hx 0
  have hval : ExampleProofs.normalizedInverse O.c (Complex.I*Kperp x)=0 := by
    simpa [prop5d_angle_zero _ (abs_lt.mp (complementary_modulus x hx).1)] using h.2
  have ha : AnalyticAt ℂ (ExampleProofs.normalizedInverse O.c) (Complex.I*Kperp x) := by simpa using h.1
  have hw := O.multiplier_reciprocal hx.2 _ ha (by rw [hval]; norm_num)
  exact ⟨hw.1,by simpa [hval] using hw.2⟩

/-- The printed statement h=K(sqrt(1-x²)) for the complete orbit:
both bounding physical lines and the whole intervening open strip. -/
theorem HalfTurningOrbit.exact_strip {x : ℝ} (O : HalfTurningOrbit x)
    (hx : 0 < |x| ∧ |x| < 1) :
    0<Kperp x ∧
      (∀ v : ℝ, ‖O.orbit.w ((v:ℂ)+Complex.I*Kperp x)‖=1) ∧
      (∀ v : ℝ, ‖O.orbit.w ((v:ℂ)-Complex.I*Kperp x)‖=1) ∧
      ∀ t : ℂ, |t.im|<Kperp x → AnalyticAt ℂ O.orbit.w t ∧ ‖O.orbit.w t‖<1 := by
  have hK := (complementary_modulus x hx).2
  have hw0 := O.vertical_disk hx (Kperp x) hK le_rfl
  have hwzero : AnalyticAt ℂ O.orbit.w 0 ∧ ‖O.orbit.w 0‖<1 := by simpa using hw0
  obtain ⟨C⟩ := ProveWalk.physical_circuit_data halfFlux x hx.2
  have hpole := O.physical_pole hx
  obtain ⟨h,hh,hu,hl,hdisk⟩ := ProveWalk.fixed_physical_strip C O.orbit hx.2
    hwzero.1 hwzero.2 (O.fixed_germ hx.2) ⟨Complex.I*Kperp x,by rw [hpole.2]; norm_num⟩
  have hle : h≤Kperp x := by
    by_contra hn
    have hr : |(Complex.I*(Kperp x:ℂ)).im|<h := by
      simpa [abs_of_pos hK] using lt_of_not_ge hn
    have hd := (hdisk _ hr).2
    rw [hpole.2,norm_one] at hd
    exact (lt_irrefl (1:ℝ)) hd
  have hge : Kperp x≤h := by
    by_contra hn
    have hlt : h<Kperp x := lt_of_not_ge hn
    have hd := O.vertical_disk hx (Kperp x-h) (by linarith) (by linarith)
    have he : Complex.I*(Kperp x:ℂ)-Complex.I*((Kperp x-h:ℝ):ℂ)=((h:ℂ)*Complex.I) := by
      push_cast; ring
    rw [he] at hd
    have hv := hu 0
    simp only [Complex.ofReal_zero,zero_add] at hv
    rw [hv] at hd
    exact (lt_irrefl (1:ℝ)) hd.2
  have heq := le_antisymm hle hge
  subst h
  exact ⟨hK,by simpa only [mul_comm] using hu,by simpa only [mul_comm] using hl,hdisk⟩

end HarperSquare.PoissonSteps
