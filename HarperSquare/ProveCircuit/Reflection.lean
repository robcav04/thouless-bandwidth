import HarperSquare.PreprintFlow
import HarperSquare.RowProofs.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
open scoped Topology ComplexConjugate
open Filter Set Matrix
namespace HarperSquare.ProveCircuit
open HarperSquare.Preprint

-- §7, paragraph following (7.2): the differentiations below are the
-- coordinate calculation behind conjugation of area and elapsed time.
lemma D_joint_analytic (f : Flux) (p : Pair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    AnalyticAt ℂ (fun a : Pair => D f a.1 a.2) p := by
  have hu : AnalyticAt ℂ (fun a : Pair => a.1) p := analyticAt_fst
  have hz : AnalyticAt ℂ (fun a : Pair => a.2) p := analyticAt_snd
  have hrow (n : ℕ) (i j : Fin 2) :
      AnalyticAt ℂ (fun a : Pair => Frow f a.1 a.2 (-1) n i j) p := by
    fin_cases i <;> fin_cases j <;> dsimp [Frow, rowOver]
    · exact (hu.add (hu.inv hp.1)).div hz hp.2
    · exact hu.sub (analyticAt_const.div hu hp.1)
    · exact hu.sub (analyticAt_const.div hu hp.1)
    · exact (hu.add (hu.inv hp.1)).mul hz
  have hord (n : ℕ) (i j : Fin 2) :
      AnalyticAt ℂ (fun a : Pair => ordered (Frow f a.1 a.2 (-1)) n i j) p := by
    induction n generalizing i j with
    | zero => exact analyticAt_const
    | succ n ih =>
      simp only [ordered, Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hrow n i 0).mul (ih 0 j)).add ((hrow n i 1).mul (ih 1 j))
  unfold D transfer Matrix.trace Matrix.diag
  simp only [Fin.sum_univ_two]
  exact (hord f.q 0 0).add (hord f.q 1 1)

lemma D_differential (f : Flux) (p v : Pair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    fderiv ℂ (fun a : Pair => D f a.1 a.2) p v =
      deriv (fun u => D f u p.2) p.1*v.1 + deriv (D f p.1) p.2*v.2 := by
  let L := fderiv ℂ (fun a : Pair => D f a.1 a.2) p
  have hd := (D_joint_analytic f p hp).differentiableAt.hasFDerivAt
  have h1 := hd.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h2 := hd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have hv : v = v.1 • (1,0) + v.2 • (0,1) := by ext <;> simp
  change L v = _
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  change v.1 * L (1,0) + v.2 * L (0,1) = _
  simp only [Function.comp_def, id_eq] at h1 h2
  rw [← h1.deriv, ← h2.deriv]
  ring

lemma physical_jacobian (p : Pair) (hp : p.2 ≠ 0) :
    DifferentiableAt ℝ physicalReflection p ∧
    ∀ v, fderiv ℝ physicalReflection p v =
      (conj v.1, -(conj p.2)^(-2:ℤ)*conj v.2) := by
  have h1 := Complex.conjCLE.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have h2 := Complex.conjCLE.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hi := ((hasDerivAt_inv (show conj p.2 ≠ 0 by simpa using hp)).hasFDerivAt.restrictScalars ℝ).comp p h2
  have h := h1.prodMk hi
  simp only [Function.comp_def, Pi.neg_apply, Complex.conjCLE_apply] at h
  refine ⟨h.differentiableAt, ?_⟩
  intro v
  rw [show physicalReflection = (fun p : Pair => (conj p.1,(conj p.2)⁻¹)) from rfl, h.fderiv]
  simp [ContinuousLinearMap.prod_apply, _root_.zpow_neg, pow_two, mul_assoc] <;> ring

/-- Direct substitution in the logarithmic area form, followed by
Hamilton's equations, exactly as in §7 after (7.2). -/
lemma mirror_calculus (f : Flux) (J : Pair → Pair) (p : Pair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hq : (J p).1 ≠ 0 ∧ (J p).2 ≠ 0)
    (α β : ℂ) (hd : DifferentiableAt ℝ J p)
    (hj : ∀ v, fderiv ℝ J p v = (α*conj v.1, β*conj v.2))
    (hc : α*β*conj (p.1*p.2) = -(J p).1*(J p).2)
    (hD : (fun a : Pair => D f (J a).1 (J a).2) =ᶠ[𝓝 p]
      (fun a => conj (D f a.1 a.2))) :
    (∀ v w : Pair,
      Complex.I*f.q*((fderiv ℝ J p v).1*(fderiv ℝ J p w).2 -
        (fderiv ℝ J p v).2*(fderiv ℝ J p w).1)/((J p).1*(J p).2) =
      conj (Complex.I*f.q*(v.1*w.2-v.2*w.1)/(p.1*p.2))) ∧
    fderiv ℝ J p (flowVelocity f p) = flowVelocity f (J p) := by
  have hl := ((D_joint_analytic f (J p) hq).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp p hd.hasFDerivAt
  have hr := Complex.conjCLE.hasFDerivAt.comp p
    ((D_joint_analytic f p hp).differentiableAt.hasFDerivAt.restrictScalars ℝ)
  simp only [Function.comp_def, Complex.conjCLE_apply] at hl hr
  have he := hD.fderiv_eq (𝕜 := ℝ)
  rw [hl.fderiv, hr.fderiv] at he
  have hh (v : Pair) :
      deriv (fun u => D f u (J p).2) (J p).1 * (α*conj v.1) +
        deriv (D f (J p).1) (J p).2 * (β*conj v.2) =
      conj (deriv (fun u => D f u p.2) p.1*v.1 + deriv (D f p.1) p.2*v.2) := by
    have h := congrArg (fun L : Pair →L[ℝ] ℂ => L v) he
    change fderiv ℂ (fun a : Pair => D f a.1 a.2) (J p) (fderiv ℝ J p v) =
      conj (fderiv ℂ (fun a : Pair => D f a.1 a.2) p v) at h
    rw [hj, D_differential f (J p) _ hq, D_differential f p _ hp] at h
    exact h
  have h1 := hh (1,0)
  have h2 := hh (0,1)
  simp only [map_one, map_zero, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  have hi : conj (Complex.I/(4*f.q:ℂ)) = -(Complex.I/(4*f.q:ℂ)) := by
    simp [map_ofNat, neg_div]
  constructor
  · intro v w
    rw [hj, hj]
    simp only [map_div₀, map_mul, map_sub, Complex.conj_I, Complex.conj_natCast]
    have hc' : α*β = -((J p).1*(J p).2)/(conj p.1*conj p.2) := by
      apply (eq_div_iff (mul_ne_zero (by simpa using hp.1) (by simpa using hp.2))).2
      simpa only [map_mul, neg_mul] using hc
    calc
      _ = Complex.I*f.q*(α*β)*(conj v.1*conj w.2-conj v.2*conj w.1)/((J p).1*(J p).2) := by ring
      _ = _ := by rw [hc']; field_simp [hq.1, hq.2]
  · rw [hj]
    unfold flowVelocity
    simp only [Prod.fst, Prod.snd, neg_div, neg_mul, map_mul, map_neg, hi]
    apply Prod.ext
    · dsimp
      calc
        _ = -(Complex.I/(4*f.q:ℂ))*deriv (D f (J p).1) (J p).2 *
            (α*β*conj (p.1*p.2)) := by rw [map_mul, ← h2]; ring
        _ = _ := by rw [hc]; ring
    · dsimp
      calc
        _ = (Complex.I/(4*f.q:ℂ))*deriv (fun u => D f u (J p).2) (J p).1 *
            (α*β*conj (p.1*p.2)) := by rw [map_mul, ← h1]; ring
        _ = _ := by rw [hc]; ring

lemma even_jacobian (p : Pair) (hp : p.2 ≠ 0) :
    DifferentiableAt ℝ (fun p : Pair => (-conj p.1,(conj p.2)⁻¹)) p ∧
    ∀ v, fderiv ℝ (fun p : Pair => (-conj p.1,(conj p.2)⁻¹)) p v =
      (-conj v.1, -(conj p.2)^(-2:ℤ)*conj v.2) := by
  have h1 := Complex.conjCLE.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have h2 := Complex.conjCLE.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hi := ((hasDerivAt_inv (show conj p.2 ≠ 0 by simpa using hp)).hasFDerivAt.restrictScalars ℝ).comp p h2
  have h := h1.neg.prodMk hi
  simp only [Function.comp_def, Pi.neg_apply, Complex.conjCLE_apply] at h
  refine ⟨h.differentiableAt, ?_⟩
  intro v
  rw [h.fderiv]
  simp [ContinuousLinearMap.prod_apply, _root_.zpow_neg, pow_two, mul_assoc] <;> ring

lemma odd_jacobian (c : ℂ) (p : Pair) (hp : p.1 ≠ 0) :
    DifferentiableAt ℝ (fun p : Pair => ((conj p.1)⁻¹,c*conj p.2)) p ∧
    ∀ v, fderiv ℝ (fun p : Pair => ((conj p.1)⁻¹,c*conj p.2)) p v =
      (-(conj p.1)^(-2:ℤ)*conj v.1,c*conj v.2) := by
  have h1 := Complex.conjCLE.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have h2 := Complex.conjCLE.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hi := ((hasDerivAt_inv (show conj p.1 ≠ 0 by simpa using hp)).hasFDerivAt.restrictScalars ℝ).comp p h1
  have h := hi.prodMk (h2.const_mul c)
  simp only [Function.comp_def, Pi.neg_apply, Complex.conjCLE_apply] at h
  refine ⟨h.differentiableAt, ?_⟩
  intro v
  rw [h.fderiv]
  simp [ContinuousLinearMap.prod_apply, _root_.zpow_neg, pow_two, mul_assoc] <;> ring

/-- §7, the direct-substitution calculation for the two stated mirrors.
The sole spectral input is their conjugation identity for D. -/
theorem reflection_calculus (f : Flux) (J : Pair → Pair)
    (hJ : J = physicalReflection ∨ J = complexReflection f)
    (p : Pair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    DifferentiableAt ℝ J p ∧
    (∀ v w : Pair,
      Complex.I*f.q*((fderiv ℝ J p v).1*(fderiv ℝ J p w).2 -
        (fderiv ℝ J p v).2*(fderiv ℝ J p w).1)/((J p).1*(J p).2) =
      conj (Complex.I*f.q*(v.1*w.2-v.2*w.1)/(p.1*p.2))) ∧
    fderiv ℝ J p (flowVelocity f p) = flowVelocity f (J p) := by
  have hu : conj p.1 ≠ 0 := by simpa using hp.1
  have hz : conj p.2 ≠ 0 := by simpa using hp.2
  have htorus : ∀ᶠ a : Pair in 𝓝 p, a.1 ≠ 0 ∧ a.2 ≠ 0 :=
    (continuousAt_fst.eventually_ne hp.1).and (continuousAt_snd.eventually_ne hp.2)
  rcases hJ with rfl | rfl
  · obtain ⟨hd,hj⟩ := physical_jacobian p hp.2
    refine ⟨hd, mirror_calculus f physicalReflection p hp ?_ 1 (-(conj p.2)^(-2:ℤ)) hd ?_ ?_ ?_⟩
    · simpa [physicalReflection] using And.intro hu (inv_ne_zero hz)
    · intro v
      simpa using hj v
    · dsimp [physicalReflection]
      simp only [map_mul, _root_.zpow_neg]
      field_simp
    · filter_upwards [htorus] with a ha
      exact (reflection_identities f a.1 a.2 ha.1 ha.2).2.2.1
  · by_cases ho : Odd f.q
    · have hc0 : zOdd f^2 ≠ 0 := pow_ne_zero _ (zpow_ne_zero _ (Complex.exp_ne_zero _))
      obtain ⟨hd,hj⟩ := odd_jacobian (zOdd f^2) p hp.1
      have hfun : complexReflection f = (fun a : Pair => ((conj a.1)⁻¹,zOdd f^2*conj a.2)) := by
        funext a; simp [complexReflection, ho]
      have hd' : DifferentiableAt ℝ (complexReflection f) p := by
        rw [hfun]; exact hd
      refine ⟨hd', mirror_calculus f (complexReflection f) p hp ?_
        (-(conj p.1)^(-2:ℤ)) (zOdd f^2) hd' ?_ ?_ ?_⟩
      · simpa [complexReflection, ho] using And.intro (inv_ne_zero hu) (mul_ne_zero hc0 hz)
      · intro v
        simpa only [hfun, neg_one_mul] using hj v
      · simp only [complexReflection, ho, ↓reduceIte]
        simp only [map_mul, _root_.zpow_neg]
        field_simp
      · filter_upwards [htorus] with a ha
        exact (reflection_identities f a.1 a.2 ha.1 ha.2).2.2.2.1
    · obtain ⟨hd,hj⟩ := even_jacobian p hp.2
      have hfun : complexReflection f = (fun a : Pair => (-conj a.1,(conj a.2)⁻¹)) := by
        funext a; simp [complexReflection, ho]
      have hd' : DifferentiableAt ℝ (complexReflection f) p := by
        rw [hfun]; exact hd
      refine ⟨hd', mirror_calculus f (complexReflection f) p hp ?_
        (-1) (-(conj p.2)^(-2:ℤ)) hd' ?_ ?_ ?_⟩
      · simpa [complexReflection, ho] using And.intro (neg_ne_zero.mpr hu) (inv_ne_zero hz)
      · intro v
        simpa only [hfun, neg_one_mul] using hj v
      · simp only [complexReflection, ho, ↓reduceIte]
        simp only [map_mul, _root_.zpow_neg]
        field_simp
      · filter_upwards [htorus] with a ha
        exact (reflection_identities f a.1 a.2 ha.1 ha.2).2.2.2.1

end HarperSquare.ProveCircuit










