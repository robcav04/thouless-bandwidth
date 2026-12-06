import HarperSquare.ProveWalk.NodeCertificate

/-! Proposition 6.5, Step 2: on each backward-node chart
the nonzero surviving wrap has both locally analytic square-root choices.
These are the local image paths used in finite chart subdivision. -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

lemma analytic_wrap_square_root (A G : TimePair → ℂ) (p : TimePair)
    (hA : AnalyticAt ℂ A p) (hG : AnalyticAt ℂ G p)
    (hA0 : A p ≠ 0) (hG0 : G p ≠ 0) :
    ∃ a b : TimePair → ℂ, AnalyticAt ℂ a p ∧ AnalyticAt ℂ b p ∧
      a p ≠ 0 ∧ b p ≠ 0 ∧
      (∀ᶠ s in 𝓝 p, a s*b s = A s ∧ b s/a s = G s) := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (A p/G p) (by decide : 0 < 2)
  have hc0 : c ≠ 0 := by
    intro he
    apply div_ne_zero hA0 hG0
    simpa only [he,zero_pow (by decide : (2:ℕ) ≠ 0)] using hc.symm
  let H : TimePair × ℂ → ℂ := fun s => s.2^2-A s.1/G s.1
  have hA' : AnalyticAt ℂ (fun s : TimePair × ℂ => A s.1) (p,c) := by
    simpa only [Function.comp_def] using! hA.comp (analyticAt_fst (p := (p,c)))
  have hG' : AnalyticAt ℂ (fun s : TimePair × ℂ => G s.1) (p,c) := by
    simpa only [Function.comp_def] using! hG.comp (analyticAt_fst (p := (p,c)))
  have hH : AnalyticAt ℂ H (p,c) := by
    simpa only [H,Pi.sub_apply,Pi.pow_apply,Pi.div_apply] using!
      (analyticAt_snd.pow 2).sub (hA'.div hG' hG0)
  have hH0 : H (p,c) = 0 := sub_eq_zero.mpr hc
  have hd : HasDerivAt (fun z : ℂ => H (p,z)) (2*c) c := by
    simpa [H] using ((hasDerivAt_id c).pow 2).sub_const (A p/G p)
  have hd0 : 2*c ≠ 0 := mul_ne_zero (by norm_num) hc0
  obtain ⟨a,ha,hana,har,_⟩ := analytic_simple_root_complex H p c (2*c) hH hH0 hd
    hd0
  let b : TimePair → ℂ := fun s => G s*a s
  have ha0 : a p ≠ 0 := by rw [ha]; exact hc0
  refine ⟨a,b,hana,hG.mul hana,ha0,mul_ne_zero hG0 ha0,?_⟩
  filter_upwards [har,hG.continuousAt.eventually_ne hG0,
    hana.continuousAt.eventually_ne ha0] with s hs hsG hsa
  have he : (a s)^2*G s = A s := (eq_div_iff hsG).mp (sub_eq_zero.mp hs)
  constructor
  · change a s*(G s*a s) = A s
    linear_combination he
  · change (G s*a s)/a s = G s
    field_simp


end HarperSquare.ProveWalk
