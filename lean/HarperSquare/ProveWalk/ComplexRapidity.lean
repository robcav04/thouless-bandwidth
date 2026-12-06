import HarperSquare.ProveWalk.ShiftHeight

/-! Proposition 6.5, Step 2: the complex momentum coordinate
agrees with the physical rapidity and is regular off the real stops. -/
set_option autoImplicit false
noncomputable section
namespace HarperSquare.ProveWalk

lemma complexMomentum_real (k : ℝ) : complexMomentum k = phase (-k) := by
  unfold complexMomentum phase
  congr 1
  push_cast
  ring

lemma complexRapidity_real (k : ℝ) (hk : Real.sin k ≠ 0) :
    complexRapidity k = (rapidity k:ℂ) := by
  rw [complexRapidity,complexMomentum_real,LayerProofs.control_phase_running k hk]

lemma complexMomentum_analytic (w : ℂ) : AnalyticAt ℂ complexMomentum w := by
  exact analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)

lemma control_analytic (v : ℂ) (hv : v ≠ 1) : AnalyticAt ℂ control v := by
  exact (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
    (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr hv.symm)

lemma complexRapidity_analytic (w : ℂ) (hw : w.im ≠ 0) : AnalyticAt ℂ complexRapidity w :=
  (control_analytic _ (complexMomentum_nonstops w hw).1).comp (complexMomentum_analytic w)

lemma complexMomentum_hasDerivAt (w : ℂ) :
    HasDerivAt complexMomentum (-Complex.I*complexMomentum w) w := by
  have he := (Complex.hasDerivAt_exp (-Complex.I*w)).comp w
    ((hasDerivAt_id w).const_mul (-Complex.I))
  change HasDerivAt (fun v : ℂ => Complex.exp (-Complex.I*v))
    (-Complex.I*Complex.exp (-Complex.I*w)) w
  simpa only [Function.comp_def,mul_comm,mul_one] using he

end HarperSquare.ProveWalk
