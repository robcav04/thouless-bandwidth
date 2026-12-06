import HarperSquare.ProveFlow.ResolvedEquations
import HarperSquare.ProveFlow.Channels
import HarperSquare.ProveFlow.Boundary

noncomputable section
open Set Filter Metric Matrix
open scoped Topology
namespace HarperSquare.ProveFlow

def hamiltonianField (a : ℂ) (H : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (a*p.1*p.2*fderiv ℂ H p (0,1),-a*p.1*p.2*fderiv ℂ H p (1,0))

theorem clm_pair_apply (L : (ℂ × ℂ) →L[ℂ] ℂ) (u z : ℂ) :
    L (u,z) = u*L (1,0)+z*L (0,1) := by
  have h : (u,z) = u • ((1,0):ℂ × ℂ)+z • ((0,1):ℂ × ℂ) := by ext <;> simp
  rw [h,map_add,map_smul,map_smul]
  rfl

theorem hamiltonianField_analytic (a : ℂ) (H : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hH : AnalyticAt ℂ H p) : AnalyticAt ℂ (hamiltonianField a H) p := by
  have hu : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) p := analyticAt_fst
  have hz : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) p := analyticAt_snd
  have hU : AnalyticAt ℂ (fun p => fderiv ℂ H p (1,0)) p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1,0):ℂ × ℂ)).analyticAt _).comp hH.fderiv
  have hZ : AnalyticAt ℂ (fun p => fderiv ℂ H p (0,1)) p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0,1):ℂ × ℂ)).analyticAt _).comp hH.fderiv
  exact (((analyticAt_const.mul hu).mul hz).mul hZ).prod
    (((analyticAt_const.mul hu).mul hz).mul hU)

theorem hamiltonianField_annihilates (a : ℂ) (H : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    fderiv ℂ H p (hamiltonianField a H p) = 0 := by
  rw [clm_pair_apply]
  dsimp only [hamiltonianField]
  ring

theorem hamiltonianField_preserves (a : ℂ) (H : ℂ × ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (α : ℂ → ℂ × ℂ)
    (hα : ∀ t ∈ ball (0:ℂ) R, HasDerivAt α (hamiltonianField a H (α t)) t)
    (hH : ∀ t ∈ ball (0:ℂ) R, AnalyticAt ℂ H (α t)) :
    ∀ t ∈ ball (0:ℂ) R, H (α t) = H (α 0) := by
  apply complex_zero_deriv_constant R hR
  intro t ht
  have hd := (hH t ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hα t ht)
  simpa only [hamiltonianField_annihilates,Function.comp_def] using hd

def torusHamiltonian (f : Flux) (p : ℂ × ℂ) : ℂ := D f p.1 p.2

theorem torusHamiltonian_analytic (f : Flux) (p : ℂ × ℂ) (hu : p.1 ≠ 0) (hz : p.2 ≠ 0) :
    AnalyticAt ℂ (torusHamiltonian f) p :=
  D_pullback_analytic_complex f analyticAt_fst analyticAt_snd hu hz

theorem hamiltonianField_partials (a : ℂ) (H : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (hH : DifferentiableAt ℂ H p) :
    hamiltonianField a H p =
      (a*p.1*p.2*deriv (fun z => H (p.1,z)) p.2,
       -a*p.1*p.2*deriv (fun u => H (u,p.2)) p.1) := by
  have hU := hH.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hZ := hH.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  simp only [Function.comp_def,id_eq] at hU hZ
  rw [hU.deriv,hZ.deriv]
  rfl

def channelHamiltonian (f : Flux) (zeroChannel : Bool) (p : ℂ × ℂ) : ℂ :=
  (ordered (fun j => scalarChannel zeroChannel (p.1+omega f^j/p.1)
    (p.1+(omega f^j)⁻¹/p.1) p.2 (r p.1^2/p.2)) f.q).trace

theorem channelHamiltonian_analytic (f : Flux) (c : Bool) (p : ℂ × ℂ)
    (hu : p.1 ≠ 0) (hv : p.2 ≠ 0) : AnalyticAt ℂ (channelHamiltonian f c) p := by
  have hU : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) p := analyticAt_fst
  have hV : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) p := analyticAt_snd
  have hR : AnalyticAt ℂ (fun p : ℂ × ℂ => r p.1) p := hU.add (hU.inv hu)
  have hrows (j : ℕ) (i k : Fin 2) : AnalyticAt ℂ
      (fun p : ℂ × ℂ => scalarChannel c (p.1+omega f^j/p.1)
        (p.1+(omega f^j)⁻¹/p.1) p.2 (r p.1^2/p.2) i k) p := by
    cases c <;> fin_cases i <;> fin_cases k
    · exact (hR.pow 2).div hV hv
    · exact hU.add (analyticAt_const.div hU hu)
    · exact hU.add (analyticAt_const.div hU hu)
    · exact hV
    · exact hV
    · exact hU.add (analyticAt_const.div hU hu)
    · exact hU.add (analyticAt_const.div hU hu)
    · exact (hR.pow 2).div hV hv
  have hprod : ∀ n i k, AnalyticAt ℂ (fun p : ℂ × ℂ =>
      ordered (fun j => scalarChannel c (p.1+omega f^j/p.1)
        (p.1+(omega f^j)⁻¹/p.1) p.2 (r p.1^2/p.2)) n i k) p := by
    intro n
    induction n with
    | zero => intro i k; exact analyticAt_const
    | succ n ih =>
      intro i k
      simp only [ordered,Matrix.mul_apply,Fin.sum_univ_two]
      exact ((hrows n i 0).mul (ih 0 k)).add ((hrows n i 1).mul (ih 1 k))
  unfold channelHamiltonian
  simp only [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]
  simpa only [Pi.add_def] using
    (hprod f.q 0 0).add (hprod f.q 1 1)

end HarperSquare.ProveFlow
