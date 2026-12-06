import HarperSquare.ProveWalk.QuarticGraph

/-! Lemma 6.4(ii): implicit differentiation of the concrete
quartic graph identifies its time reparametrization with the actual
quartic Hamiltonian vector field. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma squareQuartic_hasDerivAt (x : ℝ) (u : ℂ) :
    HasDerivAt (Preprint.squareQuartic x)
      (4*u*(1+u^2)-8*(x:ℂ)^2*u) u := by
  have hu := (hasDerivAt_id u).pow 2
  have hd := (((hasDerivAt_const u (1:ℂ)).add hu).pow 2).sub
    (hu.const_mul (4*(x:ℂ)^2))
  convert hd using 1
  · funext z
    simp only [Preprint.squareQuartic,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,id_eq] <;> ring
  · simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,id_eq,
      show 2-1 = (1:ℕ) by decide,pow_one,mul_one,zero_add,Nat.cast_ofNat]
    ring

lemma quartic_graph_derivative (x : ℝ) (g : ℂ → ℂ) (u : ℂ)
    (hg : AnalyticAt ℂ g u)
    (hlevel : (fun z => g z^2) =ᶠ[𝓝 u] Preprint.squareQuartic x) :
    2*g u*deriv g u = 4*u*(1+u^2)-8*(x:ℂ)^2*u := by
  have hd := hg.differentiableAt.hasDerivAt.pow 2
  have he := (hd.congr_of_eventuallyEq hlevel.symm).unique (squareQuartic_hasDerivAt x u)
  simpa only [show 2-1 = (1:ℕ) by decide,pow_one,Nat.cast_ofNat] using he

lemma quartic_graph_reparam_velocity (x : ℝ) (g γ : ℂ → ℂ) (t c : ℂ)
    (hg : AnalyticAt ℂ g (γ t))
    (hlevel : (fun z => g z^2) =ᶠ[𝓝 (γ t)] Preprint.squareQuartic x)
    (hγ : HasDerivAt γ (c*g (γ t)/2) t) :
    HasDerivAt (fun s : ℂ => (γ s,g (γ s)))
      (c • Preprint.squareVelocity x true (γ t,g (γ t))) t := by
  have he := quartic_graph_derivative x g (γ t) hg hlevel
  have hd := hγ.prodMk (hg.differentiableAt.hasDerivAt.comp t hγ)
  have hv : c • Preprint.squareVelocity x true (γ t,g (γ t)) =
      (c*g (γ t)/2,deriv g (γ t)*(c*g (γ t)/2)) := by
    apply Prod.ext
    · change c*(g (γ t)/2) = c*g (γ t)/2
      ring
    · change c*((γ t)*(1+(γ t)^2)-2*(x:ℂ)^2*(γ t)) =
        deriv g (γ t)*(c*g (γ t)/2)
      linear_combination (-c/4)*he
  rw [hv]
  exact hd

end HarperSquare.ProveWalk
