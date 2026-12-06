import HarperSquare.ProveFlow.ComplexDisk
import HarperSquare.ProveFlow.ComplexODEBasics

noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace HarperSquare.ProveFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The coordinate Lipschitz estimate in the chart shrinking step of Lemma
6.4(i), obtained along the straight complex time segment. -/
theorem complex_ode_parameter_dist (R : ℝ) (S : Set E) (V : E → E) (K : ℝ≥0)
    (hL : LipschitzOnWith K V S) (f g : ℂ → E)
    (hf : ∀ t ∈ ball (0:ℂ) R, HasDerivAt f (V (f t)) t)
    (hg : ∀ t ∈ ball (0:ℂ) R, HasDerivAt g (V (g t)) t)
    (hfm : ∀ t ∈ ball (0:ℂ) R, f t ∈ S)
    (hgm : ∀ t ∈ ball (0:ℂ) R, g t ∈ S)
    (z : ℂ) (hz : z ∈ ball (0:ℂ) R) :
    dist (f z) (g z) ≤ dist (f 0) (g 0)*Real.exp ((K:ℝ)*‖z‖) := by
  have hseg (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : (r:ℂ)*z ∈ ball (0:ℂ) R := by
    simp only [mem_ball,dist_eq_norm,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hr.1]
    exact (mul_le_mul_of_nonneg_right hr.2 (norm_nonneg z)).trans_lt (by simpa using hz)
  have hfd (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun a : ℝ => f ((a:ℂ)*z)) (z • V (f ((r:ℂ)*z))) r := by
    simpa only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
      (hf _ (hseg r hr)).scomp (h := fun a : ℝ => (a:ℂ)*z) r
        (Complex.ofRealCLM.hasDerivAt.mul_const z)
  have hgd (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun a : ℝ => g ((a:ℂ)*z)) (z • V (g ((r:ℂ)*z))) r := by
    simpa only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
      (hg _ (hseg r hr)).scomp (h := fun a : ℝ => (a:ℂ)*z) r
        (Complex.ofRealCLM.hasDerivAt.mul_const z)
  have hVL : LipschitzOnWith (‖z‖₊*K) (fun y => z • V y) S :=
    (lipschitzWith_smul z).comp_lipschitzOnWith hL
  have he := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ y => z • V y) (s := fun _ => S) (K := ‖z‖₊*K)
    (δ := dist (f 0) (g 0))
    (fun _ _ => hVL)
    (fun r hr => (hfd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hfd r ⟨hr.1,hr.2.le⟩).hasDerivWithinAt)
    (fun r hr => hfm _ (hseg r ⟨hr.1,hr.2.le⟩))
    (fun r hr => (hgd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hgd r ⟨hr.1,hr.2.le⟩).hasDerivWithinAt)
    (fun r hr => hgm _ (hseg r ⟨hr.1,hr.2.le⟩))
    (by simp) 1 (by constructor <;> norm_num)
  simpa [mul_comm] using he

/-- Uniform dependence on the initial coordinate turns the disk existence
estimate into a jointly continuous local flow. -/
theorem complex_ode_family_continuous (R : ℝ) (P S : Set E)
    (V : E → E) (K : ℝ≥0) (hL : LipschitzOnWith K V S)
    (α : E → ℂ → E) (hzero : ∀ p ∈ P, α p 0 = p)
    (hD : ∀ p ∈ P, ∀ t ∈ ball (0:ℂ) R, HasDerivAt (α p) (V (α p t)) t)
    (hmem : ∀ p ∈ P, ∀ t ∈ ball (0:ℂ) R, α p t ∈ S) :
    ContinuousOn (fun a : E × ℂ => α a.1 a.2) (P ×ˢ ball 0 R) := by
  let L : ℝ≥0 := ⟨Real.exp ((K:ℝ)*R),(Real.exp_pos _).le⟩
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ L
  · intro p hp t ht
    exact (hD p hp t ht).continuousAt.continuousWithinAt
  · intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    have he := complex_ode_parameter_dist R S V K hL (α p) (α q)
      (hD p hp) (hD q hq) (hmem p hp) (hmem q hq) t ht
    rw [hzero p hp,hzero q hq] at he
    have htr : ‖t‖ ≤ R := le_of_lt (by simpa only [mem_ball,dist_eq_norm,sub_zero] using ht)
    calc
      dist (α p t) (α q t) ≤ dist p q*Real.exp ((K:ℝ)*‖t‖) := he
      _ ≤ dist p q*Real.exp ((K:ℝ)*R) := by gcongr
      _ = (L:ℝ)*dist p q := by
        change dist p q * Real.exp ((K:ℝ)*R) = Real.exp ((K:ℝ)*R) * dist p q
        ring




/-- The uniform disk and joint continuity used in a shrunken ambient chart
in Lemma 6.4(i). -/
theorem complex_local_flow_of_ball_data (p₀ : E) (r R M : ℝ) (K : ℝ≥0)
    (hr : 0 < r) (hR : 0 < R) (hM : 0 ≤ M)
    (hRM : M*R ≤ r/2) (hRK : R*(K:ℝ) < 1)
    (V : E → E) (hV : AnalyticOnNhd ℂ V (closedBall p₀ r))
    (hL : LipschitzOnWith K V (closedBall p₀ r))
    (hB : ∀ y ∈ closedBall p₀ r, ‖V y‖ ≤ M) :
    ∃ α : E → ℂ → E,
      ContinuousOn (fun a : E × ℂ => α a.1 a.2) (closedBall p₀ (r/2) ×ˢ ball 0 R) ∧
      ∀ p ∈ closedBall p₀ (r/2), α p 0 = p ∧
        (∀ t ∈ ball (0:ℂ) R, HasDerivAt (α p) (V (α p t)) t) ∧
        (∀ t ∈ ball (0:ℂ) R, ‖α p t-p‖ ≤ M*R) ∧
        (∀ t ∈ ball (0:ℂ) R, α p t ∈ closedBall p₀ r) := by
  classical
  have hex (p : E) (hp : p ∈ closedBall p₀ (r/2)) := complex_ode_disk p₀ p r R M K
    hr hR hM (by simpa only [mem_closedBall,dist_eq_norm] using hp) hRM hRK V hV hL hB
  choose α hα using hex
  let F : E → ℂ → E := fun p t => if hp : p ∈ closedBall p₀ (r/2) then α p hp t else p
  have hspec (p : E) (hp : p ∈ closedBall p₀ (r/2)) :
      F p 0 = p ∧ (∀ t ∈ ball (0:ℂ) R, HasDerivAt (F p) (V (F p t)) t) ∧
      (∀ t ∈ ball (0:ℂ) R, ‖F p t-p‖ ≤ M*R) := by
    have he : F p = α p hp := by funext t; simp only [F,dite_eq_left hp]
    rw [he]
    exact hα p hp
  have hmem (p : E) (hp : p ∈ closedBall p₀ (r/2)) (t : ℂ) (ht : t ∈ ball (0:ℂ) R) :
      F p t ∈ closedBall p₀ r := by
    rw [mem_closedBall,dist_eq_norm]
    have htri := norm_add_le (F p t-p) (p-p₀)
    rw [sub_add_sub_cancel] at htri
    have hpp : ‖p-p₀‖ ≤ r/2 := by simpa only [mem_closedBall,dist_eq_norm] using hp
    linarith [(hspec p hp).2.2 t ht]
  refine ⟨F,complex_ode_family_continuous R _ _ V K hL F
    (fun p hp => (hspec p hp).1) (fun p hp => (hspec p hp).2.1) hmem,?_⟩
  intro p hp
  exact ⟨(hspec p hp).1,(hspec p hp).2.1,(hspec p hp).2.2,hmem p hp⟩

end HarperSquare.ProveFlow

