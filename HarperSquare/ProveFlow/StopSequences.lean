import HarperSquare.ProveFlow.StopBounds
import HarperSquare.ProveFlow.ResolvedLevel
import HarperSquare.ProveFlow.ResolvedEquations
import HarperSquare.ProveFlow.StopCharts
import Mathlib.Topology.Sequences

noncomputable section
open Matrix Polynomial Set Filter Metric
open scoped Topology OnePoint
namespace HarperSquare.ProveFlow

theorem exists_bounded_subsequence (a : ℕ → ℂ)
    (h : ∃ B : ℝ, ∀ᶠ n in atTop, ‖a n‖ ≤ B) :
    ∃ b : ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 b) := by
  obtain ⟨B,hB⟩ := h
  have hball : ∃ᶠ n in atTop, a n ∈ closedBall 0 B :=
    (hB.mono fun n hn => by simpa using hn).frequently
  obtain ⟨b,_,φ,hφ,hb⟩ := tendsto_subseq_of_frequently_bounded isBounded_closedBall hball
  exact ⟨b,φ,hφ,hb⟩

/-- Proposition 7.2, Step 1: the monic tick polynomial first bounds z;
the resolved monic energy polynomial then bounds the stopped slope. The
limiting constraint gives the two stopped phases, and the trace gives P(E). -/
theorem stopped_sequence_subsequence (f : Flux) (x : ℝ) (v z : ℕ → ℂ)
    (hv : Tendsto v atTop (𝓝 0)) (hvn : ∀ n, v n ≠ 0) (hzn : ∀ n, z n ≠ 0)
    (hlevel : ∀ n, D f (v n)⁻¹ (z n) = (4*x:ℂ)) :
    ∃ s E : ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (z ∘ φ) atTop (𝓝 s) ∧
      Tendsto (fun n => r ((v (φ n))⁻¹)*(z (φ n)+(z (φ n))⁻¹)) atTop (𝓝 E) ∧
      (s=Complex.I ∨ s= -Complex.I) ∧ ((P f).map Complex.ofRealHom).eval E = (4*x:ℂ) := by
  let e : ℕ → ℂ := fun n => r ((v n)⁻¹)*(z n+(z n)⁻¹)
  obtain ⟨s,φ,hφ,hzφ⟩ := exists_bounded_subsequence z (tick_stop_roots_bounded f x v z hv hvn hzn hlevel)
  have hvφ := hv.comp hφ.tendsto_atTop
  have hs : s ≠ 0 := stopped_z_limit_nonzero f x (v ∘ φ) (z ∘ φ) s hvφ hzφ
    (fun n => hvn (φ n)) (fun n => hzn (φ n)) (fun n => hlevel (φ n))
  have heq (n : ℕ) : StopProofs.resolvedTrace f (v n,z n,e n) = (4*x:ℂ) := by
    have hh := StopProofs.D_resolvedTrace f (v n)⁻¹ (z n) (inv_ne_zero (hvn n)) (hzn n)
    simp only [inv_inv] at hh
    exact hh.symm.trans (hlevel n)
  obtain ⟨E,ψ,hψ,heψ⟩ := exists_bounded_subsequence (e ∘ φ)
    (energy_stop_roots_bounded f x (v ∘ φ) (z ∘ φ) (e ∘ φ) 0 s hvφ hzφ (fun n => heq (φ n)))
  let χ := φ ∘ ψ
  have hχ : StrictMono χ := hφ.comp hψ
  have hzχ : Tendsto (z ∘ χ) atTop (𝓝 s) := hzφ.comp hψ.tendsto_atTop
  have hvχ : Tendsto (v ∘ χ) atTop (𝓝 0) := hv.comp hχ.tendsto_atTop
  have heχ : Tendsto (e ∘ χ) atTop (𝓝 E) := heψ
  have hpol (n : ℕ) : v n*e n = (1+(v n)^2)*(z n+(z n)⁻¹) := by
    dsimp only [e,r]
    field_simp [hvn n] <;> ring
  have hleft : Tendsto (fun n => v (χ n)*e (χ n)) atTop (𝓝 (0:ℂ)) := by
    simpa only [zero_mul,Function.comp_def] using hvχ.mul heχ
  have hright : Tendsto (fun n => (1+(v (χ n))^2)*(z (χ n)+(z (χ n))⁻¹)) atTop
      (𝓝 (s+s⁻¹)) := by
    have hpow := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 1)).add
      (hvχ.pow 2)).mul (hzχ.add (hzχ.inv₀ hs))
    simpa only [Function.comp_def,zero_pow (by norm_num : 2 ≠ 0),add_zero,one_mul] using hpow
  have hsz : s+s⁻¹ = 0 := by
    simp_rw [← hpol] at hright
    exact (tendsto_nhds_unique hright hleft)
  have hsign : s=Complex.I ∨ s= -Complex.I := by
    apply (sq_eq_sq_iff_eq_or_eq_neg).mp
    have hm := congrArg (fun t : ℂ => t*s) hsz
    simp only [add_mul,inv_mul_cancel₀ hs,zero_mul] at hm
    rw [Complex.I_sq]
    linear_combination hm
  have hT : Tendsto (fun n => StopProofs.resolvedTrace f (v (χ n),z (χ n),e (χ n))) atTop
      (𝓝 (StopProofs.resolvedTrace f (0,s,E))) :=
    (StopProofs.resolvedTrace_analytic f (0,s,E)).continuousAt.tendsto.comp
      (hvχ.prodMk_nhds (hzχ.prodMk_nhds heχ))
  have hTe : StopProofs.resolvedTrace f (0,s,E) = (4*x:ℂ) := by
    simp_rw [heq] at hT
    exact tendsto_nhds_unique hT tendsto_const_nhds
  rw [StopProofs.resolvedTrace_zero f s E hsign] at hTe
  exact ⟨s,E,χ,hχ,hzχ,heχ,hsign,hTe⟩

theorem resolved_level_sequence (f : Flux) (x : ℝ) (p : ResolvedLevel f x) :
    ∃ a : ℕ → TorusLevel f x,
      Tendsto (fun n => levelState f (a n).val.1 (a n).val.2) atTop (𝓝 p.val) := by
  obtain ⟨b,hb,hlim⟩ := mem_closure_iff_seq_limit.mp p.property
  choose a ha using hb
  refine ⟨a,?_⟩
  simpa only [ha] using hlim

theorem resolved_stop_infinity_source (f : Flux) (x : ℝ) (p : ResolvedLevel f x)
    (hp : p.val 0 = ∞) : p.val ∈ stopInfinitySource := by
  obtain ⟨a,ha⟩ := resolved_level_sequence f x p
  let u : ℕ → ℂ := fun n => (a n).val.1
  let z : ℕ → ℂ := fun n => (a n).val.2
  let v : ℕ → ℂ := fun n => (u n)⁻¹
  have hu (n : ℕ) : u n ≠ 0 := (a n).property.1
  have hz (n : ℕ) : z n ≠ 0 := (a n).property.2.1
  have hlevel (n : ℕ) : D f (v n)⁻¹ (z n) = (4*x:ℂ) := by
    simpa only [v,inv_inv] using (a n).property.2.2
  have h0 := ((continuous_apply 0).tendsto p.val).comp ha
  change Tendsto (fun n => (u n : OnePoint ℂ)) atTop (𝓝 (p.val 0)) at h0
  rw [hp] at h0
  have hvcoe := (sphereInv_continuous.tendsto ∞).comp h0
  change Tendsto (fun n => sphereInv (u n : OnePoint ℂ)) atTop (𝓝 (sphereInv ∞)) at hvcoe
  have hid : (fun n => sphereInv (u n : OnePoint ℂ)) = (fun n => (v n : OnePoint ℂ)) :=
    funext fun n => sphereInv_coe (u n) (hu n)
  rw [hid,sphereInv_infty] at hvcoe
  have hv : Tendsto v atTop (𝓝 0) :=
    sphere_limit_value v ((0:ℂ) : OnePoint ℂ) (OnePoint.coe_ne_infty 0) hvcoe
  obtain ⟨s,E,φ,hφ,hzφ,heφ,hsign,hE⟩ := stopped_sequence_subsequence f x v z hv
    (fun n => inv_ne_zero (hu n)) hz hlevel
  have hs : s ≠ 0 := by rcases hsign with rfl | rfl <;> simp
  have hvφ := hv.comp hφ.tendsto_atTop
  have heφ' : Tendsto (fun n => r (u (φ n))*(z (φ n)+(z (φ n))⁻¹)) atTop (𝓝 E) := by
    simpa only [v,inv_inv] using heφ
  have h1 := ((continuous_apply 1).tendsto p.val).comp ha
  change Tendsto (fun n => (z n : OnePoint ℂ)) atTop (𝓝 (p.val 1)) at h1
  have hp1 : p.val 1 = (s : OnePoint ℂ) := tendsto_nhds_unique
    (h1.comp hφ.tendsto_atTop) (OnePoint.isOpenEmbedding_coe.continuous.continuousAt.tendsto.comp hzφ)
  have hden : ∀ᶠ n in atTop, 1+(u (φ n))⁻¹^2 ≠ 0 := by
    have hd : Tendsto (fun n => 1+(v (φ n))^2) atTop (𝓝 (1:ℂ)) := by
      simpa using tendsto_const_nhds.add (hvφ.pow 2)
    exact hd.eventually_ne (by norm_num)
  have hratio : Tendsto (fun n => r (u (φ n))*(z (φ n)+(z (φ n))⁻¹)*z (φ n)/
      (1+(u (φ n))⁻¹^2)) atTop (𝓝 (E*s)) := by
    have hd : Tendsto (fun n => 1+(v (φ n))^2) atTop (𝓝 (1:ℂ)) := by
      simpa using tendsto_const_nhds.add (hvφ.pow 2)
    simpa only [div_one,v,Function.comp_def,Pi.div_def,Pi.mul_def] using (heφ'.mul hzφ).div hd (by norm_num)
  have hL : Tendsto (fun n => u (φ n)*((z (φ n))^2+1)) atTop (𝓝 (E*s)) := by
    apply hratio.congr'
    filter_upwards [hden] with n hn
    simp only [r]
    have hu2 : 1+(u (φ n))^2 ≠ 0 := by
      intro h
      apply hn
      field_simp [hu (φ n)]
      linear_combination h
    field_simp [hu (φ n),hz (φ n),hn,hu2] <;> ring_nf <;> field_simp [hu2] <;> ring
  have h2 := ((continuous_apply 2).tendsto p.val).comp ha
  change Tendsto (fun n => ((u n*((z n)^2+1):ℂ) : OnePoint ℂ)) atTop (𝓝 (p.val 2)) at h2
  have hp2 : p.val 2 = ((E*s:ℂ) : OnePoint ℂ) := tendsto_nhds_unique
    (h2.comp hφ.tendsto_atTop) (OnePoint.isOpenEmbedding_coe.continuous.continuousAt.tendsto.comp hL)
  change sphereInv (p.val 0) ≠ ∞ ∧ p.val 1 ≠ ∞ ∧ p.val 2 ≠ ∞ ∧
    sphereValue (p.val 1) ≠ 0 ∧ 1+(sphereValue (sphereInv (p.val 0)))^2 ≠ 0
  rw [hp,sphereInv_infty,hp1,hp2]
  simpa only [sphereValue_coe,zero_pow (by norm_num : 2 ≠ 0),add_zero] using
    And.intro (OnePoint.coe_ne_infty (0:ℂ))
      ⟨OnePoint.coe_ne_infty s,OnePoint.coe_ne_infty (E*s),hs,one_ne_zero⟩

end HarperSquare.ProveFlow
