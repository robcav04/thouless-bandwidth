import HarperSquare.ProveWalk.CompleteOrbitUniqueness

/-! Proposition 7.3 Step 2: translate a complete orbit
in complex elapsed time without losing its meromorphic normal forms,
its actual Hamiltonian equations, or the resolved coordinate germs. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter
namespace HarperSquare.ProveWalk

lemma analytic_translate_iff (F : ℂ → ℂ) (s t : ℂ) :
    AnalyticAt ℂ (fun a => F (a+s)) t ↔ AnalyticAt ℂ F (t+s) := by
  apply analyticAt_comp_iff_of_deriv_ne_zero (f := fun a : ℂ => a+s) (g := F) (x := t) (by fun_prop)
  rw [show deriv (fun a : ℂ => a+s) t = 1 from (hasDerivAt_id t).add_const s |>.deriv]
  norm_num

lemma meromorphic_nf_translate (F : ℂ → ℂ) (hF : MeromorphicNFOn F univ) (s : ℂ) :
    MeromorphicNFOn (fun t => F (t+s)) univ := by
  intro t _
  exact (meromorphicNFAt_comp_add_const_iff_meromorphicNFAt (f := F) (x := t) (c := s)).mpr
    (hF (mem_univ (t+s)))

def shiftOrbit {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x) (s : ℂ) :
    Preprint.CompleteLevelOrbit f x := by
  refine {
    u := fun t => Γ.u (t+s)
    z := fun t => Γ.z (t+s)
    w := fun t => Γ.w (t+s)
    u_meromorphic := meromorphic_nf_translate Γ.u Γ.u_meromorphic s
    z_meromorphic := meromorphic_nf_translate Γ.z Γ.z_meromorphic s
    w_meromorphic := meromorphic_nf_translate Γ.w Γ.w_meromorphic s
    torus_dense := ?_
    equation := ?_
    multiplier := ?_
    nonconstant := ?_ }
  · intro t
    have hshift : Tendsto (fun a : ℂ => a+s) (𝓝[≠] t) (𝓝[≠] (t+s)) := by
      simpa only [id_eq] using ((hasDerivAt_id t).add_const s).tendsto_nhdsNE (by norm_num)
    filter_upwards [hshift.eventually (Γ.torus_dense (t+s))] with a ha
    refine ⟨ha.1,ha.2.1,ha.2.2.1,?_,?_⟩
    · exact (analytic_translate_iff Γ.u s a).mpr ha.2.2.2.1
    · exact (analytic_translate_iff Γ.z s a).mpr ha.2.2.2.2
  · intro t hu hz hua hza
    have h := Γ.equation (t+s) hu hz ((analytic_translate_iff Γ.u s t).mp hua)
      ((analytic_translate_iff Γ.z s t).mp hza)
    refine ⟨h.1,?_,?_⟩
    · simpa only [Function.comp_def,id_eq,mul_one] using!
        h.2.1.comp t ((hasDerivAt_id t).add_const s)
    · simpa only [Function.comp_def,id_eq,mul_one] using!
        h.2.2.comp t ((hasDerivAt_id t).add_const s)
  · intro t hua hune
    exact Γ.multiplier (t+s) ((analytic_translate_iff Γ.u s t).mp hua) hune
  · rintro ⟨c,hc⟩
    apply Γ.nonconstant
    refine ⟨c,?_⟩
    intro t
    simpa only [sub_add_cancel] using hc (t-s)

lemma shift_orbit_coordinates {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x) (s t : ℂ) :
    (shiftOrbit Γ s).u t = Γ.u (t+s) ∧ (shiftOrbit Γ s).z t = Γ.z (t+s) ∧
      (shiftOrbit Γ s).w t = Γ.w (t+s) := ⟨rfl,rfl,rfl⟩

end HarperSquare.ProveWalk

