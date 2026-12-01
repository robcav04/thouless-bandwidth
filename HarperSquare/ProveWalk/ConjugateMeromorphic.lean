import HarperSquare.ProveWalk.MeromorphicGermBridge
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Proposition 7.3 Step 2: conjugating both elapsed time
and values preserves holomorphic and meromorphic coordinate germs.
Normal forms also preserve the values at resolved poles. -/
set_option autoImplicit false
noncomputable section
open scoped Topology ComplexConjugate
open Set Filter Metric
namespace HarperSquare.ProveWalk

def conjugateTime (f : ℂ → ℂ) : ℂ → ℂ := fun t => conj (f (conj t))

lemma analytic_conjugate_time (f : ℂ → ℂ) (x : ℂ) (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (conjugateTime f) (conj x) := by
  obtain ⟨r,hr,hA⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ (conjugateTime f) (ball (conj x) r) := by
    intro z hz
    have hz' : conj z ∈ ball x r := by
      simpa only [mem_ball,Complex.dist_conj_comm] using hz
    have h := (hA (conj z) hz').differentiableAt.conj_conj
    have hp : DifferentiableAt ℂ (conjugateTime f) z := by
      simpa only [Function.comp_def,Complex.conj_conj,conjugateTime] using! h
    exact hp.differentiableWithinAt
  exact hd.analyticOnNhd isOpen_ball (conj x) (mem_ball_self hr)

lemma meromorphic_nf_conjugate_time (f : ℂ → ℂ) (x : ℂ) (hf : MeromorphicNFAt f x) :
    MeromorphicNFAt (conjugateTime f) (conj x) := by
  have ht : Tendsto (conj : ℂ → ℂ) (𝓝 (conj x)) (𝓝 x) := by
    simpa only [Complex.conj_conj] using Complex.continuous_conj.tendsto (conj x)
  rcases hf with hzero | ⟨n,g,hga,hg0,heq⟩
  · left
    filter_upwards [ht.eventually hzero] with t ht
    simp only [conjugateTime,ht,Pi.zero_apply,map_zero]
  · right
    refine ⟨n,conjugateTime g,analytic_conjugate_time g x hga,?_,?_⟩
    · intro hz
      apply hg0
      have he := congrArg (conj : ℂ → ℂ) hz
      simpa only [conjugateTime,Complex.conj_conj,map_zero] using he
    · filter_upwards [ht.eventually heq] with t he
      have h := congrArg (conj : ℂ → ℂ) he
      simpa only [conjugateTime,Pi.smul_apply',Pi.pow_apply,Pi.sub_apply,id_eq,
        smul_eq_mul,map_mul,map_zpow₀,map_sub,Complex.conj_conj] using h

lemma meromorphic_nf_on_conjugate_time (f : ℂ → ℂ) (hf : MeromorphicNFOn f univ) :
    MeromorphicNFOn (conjugateTime f) univ := by
  intro x _
  simpa only [Complex.conj_conj] using meromorphic_nf_conjugate_time f (conj x) (hf (mem_univ _))

end HarperSquare.ProveWalk
