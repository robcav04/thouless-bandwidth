import HarperSquare.ProveWalk.AnalyticRoots
import HarperSquare.ProveWalk.LogarithmicArea
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The coordinate change in Proposition 6.2:
xi_plus=u*z, xi_minus=z/u, and Omega_ax=2*Omega. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma linear_pair_apply (L : (ℂ × ℂ) →L[ℂ] ℂ) (v : ℂ × ℂ) :
    L v = v.1*L (1,0)+v.2*L (0,1) := by
  have hv : v = v.1 • ((1,0) : ℂ × ℂ)+v.2 • ((0,1) : ℂ × ℂ) := by ext <;> simp
  conv_lhs => rw [hv,map_add,map_smul,map_smul]
  rfl

lemma areaCoefficient_comp (a b : (ℂ × ℂ) → ℂ) (F : (ℂ × ℂ) → ℂ × ℂ)
    (p : ℂ × ℂ) (ha : DifferentiableAt ℂ a (F p))
    (hb : DifferentiableAt ℂ b (F p)) (hF : DifferentiableAt ℂ F p) :
    areaCoefficient (a ∘ F) (b ∘ F) p = areaCoefficient a b (F p)*
      (((fderiv ℂ F p (1,0)).1*(fderiv ℂ F p (0,1)).2)-
        ((fderiv ℂ F p (1,0)).2*(fderiv ℂ F p (0,1)).1)) := by
  unfold areaCoefficient
  rw [fderiv_comp p ha hF,fderiv_comp p hb hF]
  simp only [ContinuousLinearMap.comp_apply,Function.comp_apply]
  rw [linear_pair_apply (fderiv ℂ a (F p)) (fderiv ℂ F p (1,0)),
    linear_pair_apply (fderiv ℂ b (F p)) (fderiv ℂ F p (0,1)),
    linear_pair_apply (fderiv ℂ a (F p)) (fderiv ℂ F p (0,1)),
    linear_pair_apply (fderiv ℂ b (F p)) (fderiv ℂ F p (1,0))]
  ring

def axialCoordinates (s : ℂ × ℂ) : ℂ × ℂ := (s.1*s.2,s.2/s.1)

lemma axialCoordinates_analytic (p : ℂ × ℂ) (hp : p.1 ≠ 0) :
    AnalyticAt ℂ axialCoordinates p :=
  (analyticAt_fst.mul analyticAt_snd).prod (analyticAt_snd.div analyticAt_fst hp)

lemma areaCoefficient_axialCoordinates (a b : (ℂ × ℂ) → ℂ) (p : ℂ × ℂ)
    (hp : p.1 ≠ 0) (ha : DifferentiableAt ℂ a (axialCoordinates p))
    (hb : DifferentiableAt ℂ b (axialCoordinates p)) :
    areaCoefficient (a ∘ axialCoordinates) (b ∘ axialCoordinates) p =
      areaCoefficient a b (axialCoordinates p)*(2*p.2/p.1) := by
  rw [areaCoefficient_comp a b axialCoordinates p ha hb
    (axialCoordinates_analytic p hp).differentiableAt]
  have hfst := hasFDerivAt_fst (𝕜 := ℂ) (p := p)
  have hsnd := hasFDerivAt_snd (𝕜 := ℂ) (p := p)
  have hdq := hsnd.mul ((hasFDerivAt_inv hp).comp p hfst)
  have hd := (hfst.mul hsnd).prodMk hdq
  change HasFDerivAt axialCoordinates _ p at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.prod_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.fst,ContinuousLinearMap.snd,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,Function.comp_apply,smul_eq_mul]
  field_simp [hp]
  <;> ring <;> norm_num [ContinuousLinearMap.fst,ContinuousLinearMap.snd]

/-- The inverse exists locally on the nonzero torus, with the chosen sign
of u. This is only a coordinate chart, not a new node or wrap choice. -/
lemma axialCoordinates_local_inverse (p : ℂ × ℂ) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ∃ G : (ℂ × ℂ) → ℂ × ℂ, G (axialCoordinates p) = p ∧
      AnalyticAt ℂ G (axialCoordinates p) ∧
      (∀ᶠ s in 𝓝 (axialCoordinates p), axialCoordinates (G s) = s) ∧
      (∀ᶠ s in 𝓝 p, G (axialCoordinates s) = s) := by
  let q := axialCoordinates p
  let A : ((ℂ × ℂ) × ℂ) → ℂ := fun s => s.2^2*s.1.2-s.1.1
  have hA : AnalyticAt ℂ A (q,p.1) := by
    exact ((analyticAt_snd.pow 2).mul (analyticAt_snd.comp analyticAt_fst)).sub
      (analyticAt_fst.comp analyticAt_fst)
  have hAz : A (q,p.1) = 0 := by
    dsimp [A,q,axialCoordinates]
    field_simp [hp.1]
    <;> ring
  have hd : HasDerivAt (fun w : ℂ => A (q,w)) (2*p.1*q.2) p.1 := by
    simpa only [A,Pi.sub_apply,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,sub_zero]
      using! (((hasDerivAt_id p.1).pow 2).mul_const q.2).sub
      (hasDerivAt_const p.1 q.1)
  have hd0 : 2*p.1*q.2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hp.1) (div_ne_zero hp.2 hp.1)
  obtain ⟨g,hg,hga,hgr,hgu⟩ := analytic_simple_root_complex A q p.1
    (2*p.1*q.2) hA hAz hd hd0
  let G : (ℂ × ℂ) → ℂ × ℂ := fun s => (g s,s.1/g s)
  have hg0 : g q ≠ 0 := by rw [hg]; exact hp.1
  have hGp : G q = p := by
    dsimp [G]
    rw [hg]
    dsimp [q,axialCoordinates]
    ext <;> simp [hp.1]
  have hGa : AnalyticAt ℂ G q := hga.prod (analyticAt_fst.div hga hg0)
  refine ⟨G,hGp,hGa,?_,?_⟩
  · filter_upwards [hgr,hga.continuousAt.eventually_ne hg0] with s hs hs0
    change (g s)^2*s.2-s.1 = 0 at hs
    dsimp [G,axialCoordinates]
    ext
    · exact mul_div_cancel₀ _ hs0
    · apply (div_eq_iff hs0).2
      apply (div_eq_iff hs0).2
      linear_combination -hs
  · have ht : Tendsto (fun s : ℂ × ℂ => (axialCoordinates s,s.1)) (𝓝 p) (𝓝 (q,p.1)) :=
      (axialCoordinates_analytic p hp.1).continuousAt.tendsto.prodMk_nhds
        continuous_fst.continuousAt.tendsto
    filter_upwards [ht hgu,continuous_fst.continuousAt.eventually_ne hp.1] with s hs hs0
    have hz : A (axialCoordinates s,s.1) = 0 := by
      dsimp [A,axialCoordinates]
      field_simp [hs0]
      <;> ring
    have heq := hs.mp hz
    dsimp [G]
    rw [heq]
    ext <;> simp [axialCoordinates,hs0]

end HarperSquare.ProveWalk
