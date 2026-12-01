import HarperSquare.ProveFlow.Complexification
import HarperSquare.ProveFlow.MeromorphicOrbit
import HarperSquare.Clock

/-! Proposition 7.2, Step 1: the slope-labelled real
stopped branches extend holomorphically to complex momentum and stay on the
same level. This uses the earlier slope-labelled analytic branches. -/
noncomputable section
open Set Filter Matrix
open scoped Topology
namespace HarperSquare.ProveFlow

theorem ordered_meromorphicAt (A : ℂ → ℕ → Mat₂ ℂ) (s : ℂ)
    (hA : ∀ j i k, MeromorphicAt (fun t => A t j i k) s) (n : ℕ) :
    ∀ i k, MeromorphicAt (fun t => ordered (A t) n i k) s := by
  induction n with
  | zero =>
    intro i k
    exact analyticAt_const.meromorphicAt
  | succ n ih =>
    intro i k
    simpa only [ordered,Matrix.mul_apply,Fin.sum_univ_two,Pi.add_def,Pi.mul_def] using
      ((hA n i 0).mul (ih 0 k)).add ((hA n i 1).mul (ih 1 k))

theorem D_comp_meromorphicAt (f : Flux) (u z : ℂ → ℂ) (s : ℂ)
    (hu : MeromorphicAt u s) (hz : MeromorphicAt z s) :
    MeromorphicAt (fun t => D f (u t) (z t)) s := by
  have hr : MeromorphicAt (fun t => r (u t)) s := hu.add hu.inv
  have hA (j : ℕ) (i k : Fin 2) : MeromorphicAt (fun t => Frow f (u t) (z t) (-1) j i k) s := by
    fin_cases i <;> fin_cases k
    · exact hr.div hz
    · change MeromorphicAt (fun t => u t-omega f^j*(-1)/(u t)) s
      exact hu.sub (analyticAt_const.meromorphicAt.div hu)
    · change MeromorphicAt (fun t => u t-(omega f^j*(-1))⁻¹/(u t)) s
      exact hu.sub (analyticAt_const.meromorphicAt.div hu)
    · exact hr.mul hz
  have hh := ordered_meromorphicAt (fun t j => Frow f (u t) (z t) (-1) j) s hA f.q
  simpa only [D,transfer,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,Pi.add_def] using
    (hh 0 0).add (hh 1 1)

def cotangentHalf (k : ℂ) : ℂ := Complex.cos (k/2)/Complex.sin (k/2)

theorem cotangentHalf_real (k : ℝ) : cotangentHalf (k:ℂ) = (rapidity k:ℂ) := by
  simp only [cotangentHalf,rapidity,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_cos,Complex.ofReal_sin]

theorem cotangentHalf_meromorphic : MeromorphicAt cotangentHalf (0:ℂ) := by
  have ha : AnalyticAt ℂ (fun k : ℂ => k/2) 0 := analyticAt_id.div_const
  exact (Complex.analyticAt_cos.comp ha).meromorphicAt.div
    ((Complex.analyticAt_sin.comp ha).meromorphicAt)

structure ComplexStopBranch (f : Flux) (x e : ℝ) (s : ℂ) where
  z : ℂ → ℂ
  factor : ℂ → ℂ
  factor_analytic : AnalyticAt ℂ factor 0
  factor_zero : factor 0 = (e:ℂ)
  formula : ∀ k, z k = s+k*factor k/4
  level : ∀ᶠ k in 𝓝[≠] (0:ℂ), D f (cotangentHalf k) (z k) = (4*x:ℂ)

theorem complex_stop_branch (f : Flux) (x e : ℝ) (hx : |x| < 1)
    (he : (P f).eval e = 4*x) (s : ℂ) (hs : s=Complex.I ∨ s= -Complex.I) :
    Nonempty (ComplexStopBranch f x e s) := by
  have ht : |4*x| < 4 := by rw [abs_mul]; norm_num; linarith
  obtain ⟨g,C,hga,hformula,hg0⟩ := prop3_resolved_stop_factorization f (4*x) e ht he s hs
  have hgr : AnalyticAt ℝ (fun k : ℝ => g (k,4*x)) 0 :=
    hga.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  obtain ⟨G,hGa,hGr⟩ := real_analytic_germ_complex_extension _ hgr
  have hG0 : G 0 = (e:ℂ) := by
    have hh := hGr.self_of_nhds
    simpa only [Complex.ofReal_zero,hg0] using hh
  let Z : ℂ → ℂ := fun k => s+k*G k/4
  have hZa : AnalyticAt ℂ Z 0 := analyticAt_const.add ((analyticAt_id.mul hGa).div_const)
  have hZ0 : Z 0 = s := by simp [Z]
  have hsn : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hZreal : (fun k : ℝ => Z k) =ᶠ[𝓝 0] (fun k => C.z (k,4*x)) := by
    filter_upwards [hGr] with k hk
    simp only [Z,hk,hformula]
  have hroot : ∀ᶠ k : ℝ in 𝓝 0, (tiedTick f k (4*x)).charpoly.eval (C.z (k,4*x)) = 0 := by
    have hc : Tendsto (fun k : ℝ => (k,4*x)) (𝓝 0) (𝓝 (0,4*x)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
    exact hc.eventually C.root
  have hZne : ∀ᶠ k : ℝ in 𝓝 0, Z k ≠ 0 := by
    have hn := hZa.continuousAt.eventually_ne (show Z 0 ≠ 0 by rw [hZ0]; exact hsn)
    have hc : Tendsto (fun k : ℝ => (k:ℂ)) (𝓝 0) (𝓝 (0:ℂ)) := by
      simpa only [Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto (x := (0:ℝ))
    exact hc.eventually hn
  have hreal : ∀ᶠ k : ℝ in 𝓝[≠] 0, D f (cotangentHalf k) (Z k) = (4*x:ℂ) := by
    filter_upwards [StopProofs.running_punctured 0,hroot.filter_mono nhdsWithin_le_nhds,
      hZreal.filter_mono nhdsWithin_le_nhds,hZne.filter_mono nhdsWithin_le_nhds] with k hk hr hzr hzn
    rw [cotangentHalf_real]
    have hz : C.z (k,4*x) ≠ 0 := by rw [← hzr]; exact hzn
    have hp := prop7_tied_tick_polynomial f k (4*x) hk ht (C.z (k,4*x)) hz
    rw [hr] at hp
    have hfac : (C.z (k,4*x)/r (rapidity k))^f.q ≠ 0 :=
      pow_ne_zero _ (div_ne_zero hz (running_controls k hk).2.1)
    have hl : D f (rapidity k) (C.z (k,4*x)) = (4*x:ℂ) := by
      simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using
        sub_eq_zero.mp ((mul_eq_zero.mp hp.symm).resolve_left hfac)
    simpa only [hzr] using hl
  have hmer := D_comp_meromorphicAt f cotangentHalf Z 0 cotangentHalf_meromorphic hZa.meromorphicAt
  have hlevel : (fun k => D f (cotangentHalf k) (Z k)) =ᶠ[𝓝[≠] (0:ℂ)] (fun _ => (4*x:ℂ)) := by
    apply (hmer.frequently_eq_iff_eventuallyEq analyticAt_const.meromorphicAt).mp
    exact (real_punctured_tendsto 0).frequently hreal.frequently
  exact ⟨⟨Z,G,hGa,hG0,fun _ => rfl,hlevel⟩⟩




/-- The resolved branch has precisely its stopped phase and its energy slope. -/
theorem stop_branch_analytic {f : Flux} {x e : ℝ} {s : ℂ}
    (B : ComplexStopBranch f x e s) : AnalyticAt ℂ B.z 0 := by
  have he : B.z = (fun k => s+k*B.factor k/4) := funext B.formula
  rw [he]
  exact analyticAt_const.add ((analyticAt_id.mul B.factor_analytic).div_const)

theorem stop_branch_zero {f : Flux} {x e : ℝ} {s : ℂ}
    (B : ComplexStopBranch f x e s) : B.z 0 = s := by
  rw [B.formula]
  simp

theorem stop_branch_deriv {f : Flux} {x e : ℝ} {s : ℂ}
    (B : ComplexStopBranch f x e s) : HasDerivAt B.z ((e:ℂ)/4) 0 := by
  have he : B.z = (fun k => s+k*B.factor k/4) := funext B.formula
  rw [he]
  simpa only [Pi.mul_def,id_eq,one_mul,zero_mul,add_zero,B.factor_zero] using
    (((hasDerivAt_id (0:ℂ)).mul B.factor_analytic.differentiableAt.hasDerivAt).div_const 4).const_add s

/-- Distinct energy slopes separate the branches in one stopped cluster. -/
theorem stop_branch_same_cluster_ne {f : Flux} {x e d : ℝ} {s : ℂ}
    (B : ComplexStopBranch f x e s) (C : ComplexStopBranch f x d s) (hed : e ≠ d) :
    ∀ᶠ k in 𝓝[≠] (0:ℂ), B.z k ≠ C.z k := by
  have ha : AnalyticAt ℂ (fun k => B.factor k-C.factor k) 0 := B.factor_analytic.sub C.factor_analytic
  have hzero : B.factor 0-C.factor 0 ≠ 0 := by
    rw [B.factor_zero,C.factor_zero]
    exact sub_ne_zero.mpr (fun h => hed (Complex.ofReal_injective h))
  have hn := ha.continuousAt.eventually_ne hzero
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with k hk hkn
  have hk0 : k ≠ 0 := by simpa only [mem_compl_iff,mem_singleton_iff] using hkn
  intro heq
  have heq' : k*(B.factor k-C.factor k)=0 := by
    rw [B.formula,C.formula] at heq
    linear_combination 4*heq
  exact mul_ne_zero hk0 hk heq'

/-- The two stopped phase clusters remain disjoint on the complex disk. -/
theorem stop_branch_other_cluster_ne {f : Flux} {x e d : ℝ} {s t : ℂ}
    (B : ComplexStopBranch f x e s) (C : ComplexStopBranch f x d t) (hst : s ≠ t) :
    ∀ᶠ k in 𝓝[≠] (0:ℂ), B.z k ≠ C.z k := by
  have hn : B.z 0-C.z 0 ≠ 0 := by rw [stop_branch_zero B,stop_branch_zero C]; exact sub_ne_zero.mpr hst
  have ha : AnalyticAt ℂ (fun k => B.z k-C.z k) 0 := (stop_branch_analytic B).sub (stop_branch_analytic C)
  filter_upwards [(ha.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with k hk
  exact sub_ne_zero.mp hk

end HarperSquare.ProveFlow
