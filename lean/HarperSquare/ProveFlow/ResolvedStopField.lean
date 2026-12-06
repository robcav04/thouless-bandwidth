import HarperSquare.ProveFlow.ComplexStability
import HarperSquare.ProveFlow.StoppedBranches
import HarperSquare.StopProofs.TransferStop

/-! Proposition 7.2, Step 1: the earlier resolved-row coordinates express
the stopped level as two holomorphic first integrals. Their common Hamiltonian
field extends across the stopped branches; P'(E) ≠ 0 makes it nonzero there. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace HarperSquare.ProveFlow
open StopProofs

abbrev StopAmbient := ℂ × ℂ × ℂ

def traceV (f : Flux) (p : StopAmbient) : ℂ := fderiv ℂ (resolvedTrace f) p (1,0,0)

theorem traceV_analytic (f : Flux) (p : StopAmbient) : AnalyticAt ℂ (traceV f) p := by
  change AnalyticAt ℂ (fun p => (ContinuousLinearMap.apply ℂ ℂ ((1,0,0):StopAmbient))
    (fderiv ℂ (resolvedTrace f) p)) p
  exact ((ContinuousLinearMap.apply ℂ ℂ ((1,0,0):StopAmbient)).analyticAt _).comp
    (resolvedTrace_analytic f p).fderiv

def stopConstraint (p : StopAmbient) : ℂ := p.1*p.2.2/(1+p.1^2)-(p.2.1+p.2.1⁻¹)

def resolvedStopVelocity (f : Flux) (p : StopAmbient) : StopAmbient :=
  let v := p.1
  let z := p.2.1
  let E := p.2.2
  let a : ℂ := Complex.I/(4*f.q)
  (-a*z*(v*traceZ f p+(1+v^2)*(1-z⁻¹^2)*traceE f p),
   a*z*(v*traceV f p-(1-v^2)*E/(1+v^2)*traceE f p),
   a*z*((1-v^2)*E/(1+v^2)*traceZ f p+(1+v^2)*(1-z⁻¹^2)*traceV f p))

theorem resolvedStopVelocity_analytic (f : Flux) (p : StopAmbient)
    (hz : p.2.1 ≠ 0) (hv : 1+p.1^2 ≠ 0) : AnalyticAt ℂ (resolvedStopVelocity f) p := by
  have hV : AnalyticAt ℂ (fun p : StopAmbient => p.1) p := analyticAt_fst
  have hZ : AnalyticAt ℂ (fun p : StopAmbient => p.2.1) p := analyticAt_fst.comp analyticAt_snd
  have hE : AnalyticAt ℂ (fun p : StopAmbient => p.2.2) p := analyticAt_snd.comp analyticAt_snd
  have hden : AnalyticAt ℂ (fun p : StopAmbient => 1+p.1^2) p := analyticAt_const.add (hV.pow 2)
  have hnum : AnalyticAt ℂ (fun p : StopAmbient => 1-p.1^2) p := analyticAt_const.sub (hV.pow 2)
  have hzinv : AnalyticAt ℂ (fun p : StopAmbient => 1-p.2.1⁻¹^2) p := analyticAt_const.sub ((hZ.inv hz).pow 2)
  have hTv := traceV_analytic f p
  have hTz := traceZ_analytic f p
  have hTe := traceE_analytic f p
  have ha : AnalyticAt ℂ (fun _ : StopAmbient => (Complex.I/(4*f.q):ℂ)) p := analyticAt_const
  change AnalyticAt ℂ (fun p : StopAmbient =>
    (-(Complex.I/(4*f.q))*p.2.1*(p.1*traceZ f p+(1+p.1^2)*(1-p.2.1⁻¹^2)*traceE f p),
     Complex.I/(4*f.q)*p.2.1*(p.1*traceV f p-(1-p.1^2)*p.2.2/(1+p.1^2)*traceE f p),
     Complex.I/(4*f.q)*p.2.1*((1-p.1^2)*p.2.2/(1+p.1^2)*traceZ f p+
       (1+p.1^2)*(1-p.2.1⁻¹^2)*traceV f p))) p
  exact ((ha.neg.mul hZ).mul ((hV.mul hTz).add ((hden.mul hzinv).mul hTe))).prod
    (((ha.mul hZ).mul ((hV.mul hTv).sub (((hnum.mul hE).div hden hv).mul hTe))).prod
      ((ha.mul hZ).mul ((((hnum.mul hE).div hden hv).mul hTz).add ((hden.mul hzinv).mul hTv))))

theorem clm_triple_apply (L : StopAmbient →L[ℂ] ℂ) (v z E : ℂ) :
    L (v,z,E) = v*L (1,0,0)+z*L (0,1,0)+E*L (0,0,1) := by
  have hp : (v,z,E) = v • ((1,0,0):StopAmbient)+z • ((0,1,0):StopAmbient)+E • ((0,0,1):StopAmbient) := by
    ext <;> simp [smul_eq_mul]
  rw [hp,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

/-- The resolved trace remains the same first integral across the stop. -/
theorem resolvedStopVelocity_trace (f : Flux) (p : StopAmbient) :
    fderiv ℂ (resolvedTrace f) p (resolvedStopVelocity f p) = 0 := by
  rw [show resolvedStopVelocity f p =
    ((resolvedStopVelocity f p).1,(resolvedStopVelocity f p).2.1,(resolvedStopVelocity f p).2.2) from rfl,
    clm_triple_apply]
  simp only [resolvedStopVelocity,traceV,traceZ,traceE]
  ring

theorem resolvedStopVelocity_stop_nonzero (f : Flux) (x e : ℝ) (hx : |x| < 1)
    (he : (P f).eval e = 4*x) (s : ℂ) (hs : s=Complex.I ∨ s= -Complex.I) :
    (resolvedStopVelocity f (0,s,(e:ℂ))).1 ≠ 0 := by
  have hxb : x ∈ band := abs_lt.mp hx
  have hd : (P f).derivative.eval e ≠ 0 :=
    ((prop1_simple_roots f x hxb).2 e ((mem_levelRoots_iff f x e).mpr he)).2
  have hTe : traceE f (0,s,(e:ℂ)) ≠ 0 := by
    rw [traceE_zero f s (e:ℂ) hs,Polynomial.derivative_map]
    have hv := Polynomial.eval_map_apply (p := (P f).derivative) Complex.ofRealHom e
    simp only [Complex.ofRealHom_eq_coe] at hv
    rw [hv]
    exact Complex.ofReal_ne_zero.mpr hd
  have hsn : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hs2 : s^2 = -1 := by rcases hs with rfl | rfl <;> simp
  have hsi : 1-s⁻¹^2 = 2 := by rw [inv_pow,hs2]; norm_num
  have hq : (4*f.q:ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr f.q_pos.ne')
  have hn : (-Complex.I/(4*f.q):ℂ)*s*(2*traceE f (0,s,(e:ℂ))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hq) hsn)
      (mul_ne_zero (by norm_num) hTe)
  simpa only [resolvedStopVelocity,zero_pow (by norm_num : 2 ≠ 0),zero_mul,add_zero,
    zero_add,one_mul,hsi,neg_div] using hn




/-- A vanishing derivative on the complex time disk preserves a first integral. -/
theorem complex_zero_deriv_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : ℝ) (hR : 0 < R) (f : ℂ → E)
    (hD : ∀ t ∈ Metric.ball (0:ℂ) R, HasDerivAt f 0 t) :
    ∀ t ∈ Metric.ball (0:ℂ) R, f t = f 0 := by
  intro t ht
  have hn := (convex_ball (0:ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hD t ht).hasDerivWithinAt) (C := (0:ℝ))
    (fun _ _ => by simp) (Metric.mem_ball_self hR) ht
  have hz : ‖f t-f 0‖ = 0 := le_antisymm (by simpa only [zero_mul] using hn) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

theorem resolved_stop_preserves_trace (f : Flux) (R : ℝ) (hR : 0 < R)
    (α : ℂ → StopAmbient)
    (hα : ∀ t ∈ Metric.ball (0:ℂ) R, HasDerivAt α (resolvedStopVelocity f (α t)) t) :
    ∀ t ∈ Metric.ball (0:ℂ) R, resolvedTrace f (α t) = resolvedTrace f (α 0) := by
  apply complex_zero_deriv_constant R hR
  intro t ht
  have hd := (resolvedTrace_analytic f (α t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hα t ht)
  rw [resolvedStopVelocity_trace] at hd
  exact hd

/-- The second first integral expresses the relation between energy and the
original coordinates. It is preserved also at v=0. -/
theorem resolved_stop_constraint_deriv (f : Flux) (α : ℂ → StopAmbient) (t : ℂ)
    (hα : HasDerivAt α (resolvedStopVelocity f (α t)) t)
    (hz : (α t).2.1 ≠ 0) (hv : 1+(α t).1^2 ≠ 0) :
    HasDerivAt (fun s => stopConstraint (α s)) 0 t := by
  have hV : HasDerivAt (fun s => (α s).1) (resolvedStopVelocity f (α t)).1 t :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hα
  have hZ : HasDerivAt (fun s => (α s).2.1) (resolvedStopVelocity f (α t)).2.1 t :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).hasFDerivAt.comp_hasDerivAt t hα
  have hE : HasDerivAt (fun s => (α s).2.2) (resolvedStopVelocity f (α t)).2.2 t :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).hasFDerivAt.comp_hasDerivAt t hα
  have hden := (hV.pow 2).const_add (1:ℂ)
  have hnum := hV.mul hE
  have hF := (hnum.div hden hv).sub (hZ.add (hZ.inv hz))
  simp only [Pi.pow_apply,Pi.mul_apply] at hF
  convert hF using 1 <;> (try rfl)
  dsimp only [resolvedStopVelocity]
  have hq : (f.q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr f.q_pos.ne'
  field_simp [hv,hz,hq]
  ring

theorem resolved_stop_preserves_constraint (f : Flux) (R : ℝ) (hR : 0 < R)
    (α : ℂ → StopAmbient)
    (hα : ∀ t ∈ Metric.ball (0:ℂ) R, HasDerivAt α (resolvedStopVelocity f (α t)) t)
    (hz : ∀ t ∈ Metric.ball (0:ℂ) R, (α t).2.1 ≠ 0)
    (hv : ∀ t ∈ Metric.ball (0:ℂ) R, 1+(α t).1^2 ≠ 0) :
    ∀ t ∈ Metric.ball (0:ℂ) R, stopConstraint (α t) = stopConstraint (α 0) := by
  exact complex_zero_deriv_constant R hR _ (fun t ht =>
    resolved_stop_constraint_deriv f α t (hα t ht) (hz t ht) (hv t ht))

end HarperSquare.ProveFlow

