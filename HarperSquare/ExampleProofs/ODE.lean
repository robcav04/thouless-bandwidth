import HarperSquare.Reduction
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Sequences

noncomputable section
open Set Filter
open scoped Topology
namespace HarperSquare.ExampleProofs

theorem local_ode_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E→E) (hV : ContDiff ℝ 1 V) (f g : ℝ→E) (a : ℝ)
    (hf : ∀ᶠ t in 𝓝 a, HasDerivAt f (V (f t)) t)
    (hg : ∀ᶠ t in 𝓝 a, HasDerivAt g (V (g t)) t) (h0 : f a=g a) :
    f=ᶠ[𝓝 a] g := by
  obtain ⟨K,s,hs,hL⟩ := (hV.contDiffAt (x := f a)).exists_lipschitzOnWith
  have hfa := (hf.self_of_nhds).continuousAt
  have hga := (hg.self_of_nhds).continuousAt
  have hfr : ∀ᶠ t in 𝓝 a, f t∈s := hfa.tendsto.eventually hs
  have hgr : ∀ᶠ t in 𝓝 a, g t∈s := hga.tendsto.eventually (h0 ▸ hs)
  exact ODE_solution_unique_of_eventually (v := fun _ => V) (s := fun _ => s)
    (Eventually.of_forall fun _ => hL) (hf.and hfr) (hg.and hgr) h0

theorem analytic_ode_propagation (f P : ℂ→ℂ) (hP : ContDiff ℝ 1 P)
    (hnormal : ∀ z, AnalyticAt ℂ f z ∨ Tendsto (fun u => ‖f u‖) (𝓝[≠] z) atTop)
    (hODE : ∀ z, AnalyticAt ℂ f z → deriv (deriv f) z=P (f z))
    (z0 c : ℂ) (hc : c ≠ 0) (g : ℝ → (ℂ × ℂ))
    (hg : ∀ t, HasDerivAt g ((g t).2,c^2*P (g t).1) t)
    (hinit : AnalyticAt ℂ f z0)
    (hval : (f z0,c*deriv f z0)=g 0) :
    ∀ t : ℝ, AnalyticAt ℂ f (z0+c*t) ∧
      (f (z0+c*t),c*deriv f (z0+c*t))=g t := by
  let γ : ℝ→ℂ := fun t => z0+c*t
  let F : ℝ → (ℂ × ℂ) := fun t => (f (γ t),c*deriv f (γ t))
  let V : (ℂ × ℂ) → (ℂ × ℂ) := fun p => (p.2,c^2*P p.1)
  have hVc : ContDiff ℝ 1 V := by dsimp [V]; fun_prop
  have hγ : Continuous γ := by dsimp [γ]; fun_prop
  have hFd (t : ℝ) (ht : AnalyticAt ℂ f (γ t)) : HasDerivAt F (V (F t)) t := by
    have hlin : HasDerivAt (fun a : ℂ => z0+c*a) c (t:ℂ) := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id (t:ℂ)).const_mul c).const_add z0
    have h1 := (ht.differentiableAt.hasDerivAt.comp (t:ℂ) hlin).comp_ofReal
    have h2 := ((ht.deriv.differentiableAt.hasDerivAt.comp (t:ℂ) hlin).comp_ofReal).const_mul c
    convert! h1.prodMk h2 using 1
    dsimp [V,F,γ]
    rw [hODE (γ t) ht]
    ext <;> ring
  have hgd (t : ℝ) : HasDerivAt g (V (g t)) t := hg t
  let E : Set ℝ := {t | AnalyticAt ℂ f (γ t) ∧ F t=g t}
  have hopen : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have han : ∀ᶠ s in 𝓝 t, AnalyticAt ℂ f (γ s) :=
      hγ.continuousAt.tendsto.eventually ht.1.eventually_analyticAt
    have he := local_ode_unique V hVc F g t
      (han.mono fun s hs => hFd s hs) (Eventually.of_forall hgd) ht.2
    filter_upwards [han,he] with s hs hes
    exact ⟨hs,hes⟩
  have hclosed : IsClosed E := by
    apply IsSeqClosed.isClosed
    intro u t hu hlim
    by_cases hh : ∃ n, u n=t
    · obtain ⟨n,hn⟩ := hh
      exact hn ▸ hu n
    have hne (n : ℕ) : u n≠t := by intro he; exact hh ⟨n,he⟩
    have hpath : Tendsto (fun n => γ (u n)) atTop (𝓝[≠] (γ t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hγ.continuousAt.tendsto.comp hlim,Eventually.of_forall fun n => ?_⟩
      simp only [mem_compl_iff,mem_singleton_iff]
      intro he
      have he' : (u n:ℂ)=(t:ℂ) := mul_left_cancel₀ hc (add_left_cancel he)
      exact hne n (Complex.ofReal_injective he')
    have hfirst (n : ℕ) : f (γ (u n))=(g (u n)).1 := congrArg Prod.fst (hu n).2
    have hfinite : Tendsto (fun n => ‖f (γ (u n))‖) atTop (𝓝 ‖(g t).1‖) := by
      have hh := ((hgd t).continuousAt.fst.tendsto.comp hlim).norm
      exact hh.congr' (Eventually.of_forall fun n => congrArg norm (hfirst n).symm)
    have han : AnalyticAt ℂ f (γ t) := by
      rcases hnormal (γ t) with h | h
      · exact h
      · exact False.elim (not_tendsto_atTop_of_tendsto_nhds hfinite (h.comp hpath))
    refine ⟨han,?_⟩
    have hFt := (hFd t han).continuousAt.tendsto.comp hlim
    have hgt := (hgd t).continuousAt.tendsto.comp hlim
    exact tendsto_nhds_unique (hFt.congr' (Eventually.of_forall fun n => (hu n).2)) hgt
  have hnonempty : E.Nonempty := by
    refine ⟨0,?_,?_⟩
    · simpa [γ] using hinit
    · simpa [F,γ] using hval
  have hclopen : IsClopen E := ⟨hclosed,hopen⟩
  have hall : E=univ := hclopen.eq_univ hnonempty
  intro t
  exact (show t∈E by rw [hall]; trivial)

theorem analytic_ode_propagation_on (f P : ℂ→ℂ) (hP : ContDiff ℝ 1 P)
    (hnormal : ∀ z, AnalyticAt ℂ f z ∨ Tendsto (fun u => ‖f u‖) (𝓝[≠] z) atTop)
    (hODE : ∀ z, AnalyticAt ℂ f z → deriv (deriv f) z=P (f z))
    (z0 c : ℂ) (hc : c ≠ 0) (g : ℝ → (ℂ × ℂ))
    (U : Set ℝ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hg : ∀ t∈U, HasDerivAt g ((g t).2,c^2*P (g t).1) t)
    (a : ℝ) (ha : a∈U)
    (hinit : AnalyticAt ℂ f (z0+c*a))
    (hval : (f (z0+c*a),c*deriv f (z0+c*a))=g a) :
    ∀ t∈U, AnalyticAt ℂ f (z0+c*t) ∧
      (f (z0+c*t),c*deriv f (z0+c*t))=g t := by
  let γ : ℝ→ℂ := fun t => z0+c*t
  let F : ℝ → (ℂ × ℂ) := fun t => (f (γ t),c*deriv f (γ t))
  let V : (ℂ × ℂ) → (ℂ × ℂ) := fun p => (p.2,c^2*P p.1)
  have hVc : ContDiff ℝ 1 V := by dsimp [V]; fun_prop
  have hγ : Continuous γ := by dsimp [γ]; fun_prop
  have hFd (t : ℝ) (ht : AnalyticAt ℂ f (γ t)) : HasDerivAt F (V (F t)) t := by
    have hlin : HasDerivAt (fun a : ℂ => z0+c*a) c (t:ℂ) := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id (t:ℂ)).const_mul c).const_add z0
    have h1 := (ht.differentiableAt.hasDerivAt.comp (t:ℂ) hlin).comp_ofReal
    have h2 := ((ht.deriv.differentiableAt.hasDerivAt.comp (t:ℂ) hlin).comp_ofReal).const_mul c
    convert! h1.prodMk h2 using 1
    dsimp [V,F,γ]
    rw [hODE (γ t) ht]
    ext <;> ring
  have hgd (t : ℝ) (ht : t∈U) : HasDerivAt g (V (g t)) t := hg t ht
  let E : Set ℝ := {t | t∈U ∧ AnalyticAt ℂ f (γ t) ∧ F t=g t}
  have hopen : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have han : ∀ᶠ s in 𝓝 t, AnalyticAt ℂ f (γ s) :=
      hγ.continuousAt.tendsto.eventually ht.2.1.eventually_analyticAt
    have he := ExampleProofs.local_ode_unique V hVc F g t
      (han.mono fun s hs => hFd s hs)
      ((show ∀ᶠ s in 𝓝 t, s∈U from hU.mem_nhds ht.1).mono fun s hs => hgd s hs) ht.2.2
    filter_upwards [hU.mem_nhds ht.1,han,he] with s hsU hs hes
    exact ⟨hsU,hs,hes⟩
  have hclosed : closure E ∩ U ⊆ E := by
    intro t ht
    obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp ht.1
    by_cases hh : ∃ n, u n=t
    · obtain ⟨n,hn⟩ := hh
      exact hn ▸ hu n
    have hne (n : ℕ) : u n≠t := by intro he; exact hh ⟨n,he⟩
    have hpath : Tendsto (fun n => γ (u n)) atTop (𝓝[≠] (γ t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hγ.continuousAt.tendsto.comp hlim,Eventually.of_forall fun n => ?_⟩
      simp only [mem_compl_iff,mem_singleton_iff]
      intro he
      have he' : (u n:ℂ)=(t:ℂ) := mul_left_cancel₀ hc (add_left_cancel he)
      exact hne n (Complex.ofReal_injective he')
    have hfirst (n : ℕ) : f (γ (u n))=(g (u n)).1 := congrArg Prod.fst (hu n).2.2
    have hfinite : Tendsto (fun n => ‖f (γ (u n))‖) atTop (𝓝 ‖(g t).1‖) := by
      have hh := ((hgd t ht.2).continuousAt.fst.tendsto.comp hlim).norm
      exact hh.congr' (Eventually.of_forall fun n => congrArg norm (hfirst n).symm)
    have han : AnalyticAt ℂ f (γ t) := by
      rcases hnormal (γ t) with h | h
      · exact h
      · exact False.elim (not_tendsto_atTop_of_tendsto_nhds hfinite (h.comp hpath))
    refine ⟨ht.2,han,?_⟩
    have hFt := (hFd t han).continuousAt.tendsto.comp hlim
    have hgt := (hgd t ht.2).continuousAt.tendsto.comp hlim
    exact tendsto_nhds_unique (hFt.congr' (Eventually.of_forall fun n => (hu n).2.2)) hgt
  have hnonempty : (U ∩ E).Nonempty := ⟨a,ha,ha,hinit,hval⟩
  have hall : U⊆E := hUc.subset_of_closure_inter_subset hopen hnonempty hclosed
  intro t ht
  exact (hall ht).2

end HarperSquare.ExampleProofs
