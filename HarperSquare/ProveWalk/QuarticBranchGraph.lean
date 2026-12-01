import HarperSquare.ProveWalk.QuarticDerivatives

/-! Lemma 6.4(ii): at a quartic branch point use R as
local coordinate and solve analytically for u. The nonzero second
velocity is exactly the simple-root condition for this implicit chart. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma square_patch_graph_vertical (x : ℝ) (p : Preprint.SquarePatch x)
    (hp : p.val.1*(1+p.val.1^2)-2*(x:ℂ)^2*p.val.1 ≠ 0) :
    ∃ g : ℂ → ℂ, ∃ e : OpenPartialHomeomorph (Preprint.SquarePatch x) ℂ,
      g p.val.2 = p.val.1 ∧ AnalyticAt ℂ g p.val.2 ∧ p ∈ e.source ∧
      (∀ q, e q = q.val.2) ∧ ∀ z ∈ e.target, (e.symm z).val = (g z,z) := by
  let H : TimePair → ℂ := fun q => q.1^2-Preprint.squareQuartic x q.2
  have hHa : AnalyticAt ℂ H (p.val.2,p.val.1) := by
    dsimp only [H]
    unfold Preprint.squareQuartic
    exact (analyticAt_fst.pow 2).sub (((analyticAt_const.add (analyticAt_snd.pow 2)).pow 2).sub
      (analyticAt_const.mul (analyticAt_snd.pow 2)))
  let d : ℂ := -4*(p.val.1*(1+p.val.1^2)-2*(x:ℂ)^2*p.val.1)
  have hd : HasDerivAt (fun z : ℂ => H (p.val.2,z)) d p.val.1 := by
    convert (hasDerivAt_const p.val.1 (p.val.2^2)).sub
      (squareQuartic_hasDerivAt x p.val.1) using 1
    dsimp only [d]
    ring
  have hd0 : d ≠ 0 := mul_ne_zero (by norm_num) hp
  obtain ⟨g,e,hg0,hga,hpe,hfst,hinv⟩ := analytic_level_graph H (p.val.2,p.val.1) d hHa hd hd0
  have hHp : H (p.val.2,p.val.1) = 0 := sub_eq_zero.mpr p.property
  let h : {q : TimePair | H q = H (p.val.2,p.val.1)} ≃ₜ Preprint.SquarePatch x :=
    (Homeomorph.prodComm ℂ ℂ).subtype (fun q => by
      change H q = H (p.val.2,p.val.1) ↔ q.1^2 = Preprint.squareQuartic x q.2
      rw [hHp]
      exact sub_eq_zero)
  let e' := h.symm.toOpenPartialHomeomorph.trans e
  refine ⟨g,e',hg0,hga,?_,?_,?_⟩
  · exact ⟨trivial,hpe⟩
  · intro q
    exact hfst (h.symm q)
  · intro z hz
    have he := hinv z hz.1
    change ((e.symm z).val.2,(e.symm z).val.1) = (g z,z)
    rw [he]

lemma quartic_vertical_graph_derivative (x : ℝ) (g : ℂ → ℂ) (R : ℂ)
    (hg : AnalyticAt ℂ g R)
    (hlevel : (fun z : ℂ => z^2) =ᶠ[𝓝 R] (fun z => Preprint.squareQuartic x (g z))) :
    2*R = (4*g R*(1+(g R)^2)-8*(x:ℂ)^2*g R)*deriv g R := by
  have hd := (hasDerivAt_id R).pow 2
  have hc := (squareQuartic_hasDerivAt x (g R)).comp R hg.differentiableAt.hasDerivAt
  have he := (hd.congr_of_eventuallyEq hlevel.symm).unique hc
  simpa only [id_eq,show 2-1 = (1:ℕ) by decide,pow_one,mul_one,Nat.cast_ofNat] using he

lemma quartic_vertical_reparam_velocity (x : ℝ) (g γ : ℂ → ℂ) (t c : ℂ)
    (hg : AnalyticAt ℂ g (γ t))
    (hlevel : (fun z : ℂ => z^2) =ᶠ[𝓝 (γ t)] (fun z => Preprint.squareQuartic x (g z)))
    (hγ : HasDerivAt γ (c*(g (γ t)*(1+(g (γ t))^2)-2*(x:ℂ)^2*g (γ t))) t) :
    HasDerivAt (fun s : ℂ => (g (γ s),γ s))
      (c • Preprint.squareVelocity x true (g (γ t),γ t)) t := by
  have he := quartic_vertical_graph_derivative x g (γ t) hg hlevel
  have hd := (hg.differentiableAt.hasDerivAt.comp t hγ).prodMk hγ
  have hv : c • Preprint.squareVelocity x true (g (γ t),γ t) =
      (deriv g (γ t)*(c*(g (γ t)*(1+(g (γ t))^2)-2*(x:ℂ)^2*g (γ t))),
        c*(g (γ t)*(1+(g (γ t))^2)-2*(x:ℂ)^2*g (γ t))) := by
    apply Prod.ext
    · change c*(γ t/2) =
        deriv g (γ t)*(c*(g (γ t)*(1+(g (γ t))^2)-2*(x:ℂ)^2*g (γ t)))
      linear_combination (c/4)*he
    · rfl
  rw [hv]
  exact hd

end HarperSquare.ProveWalk
