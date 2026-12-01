import HarperSquare.ProveWalk.FixedOrbitReflection
import HarperSquare.ProveWalk.UnitPhysicalLines
import HarperSquare.ProveWalk.ComplexGerms
import HarperSquare.ProveWalk.CutTraceZero

/-! Proposition 7.3 Step 1, last even-q observation:
the even fixed locus has unit z, including limits of resolved germs.
There w=0 would give u=i and D=0 by Lemma 5.2, contradicting x nonzero. -/
set_option autoImplicit false
noncomputable section
open scoped Topology ComplexConjugate
open Set Filter
namespace HarperSquare.ProveWalk

lemma even_fixed_z_conjugate {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (hq : Even f.q)
    (hfixed : ∀ᶠ t in 𝓝[≠] (0:ℂ), (Γ.u (conj t),Γ.z (conj t)) =
      Preprint.complexReflection f (Γ.u t,Γ.z t)) :
    conjugateTime Γ.z = (fun t => (Γ.z t)⁻¹) := by
  have hno : ¬ Odd f.q := by
    rintro ⟨b,hb⟩
    obtain ⟨a,ha⟩ := hq
    omega
  have hlocal : conjugateTime Γ.z =ᶠ[𝓝[≠] (0:ℂ)] (fun t => (Γ.z t)⁻¹) := by
    filter_upwards [hfixed] with t ht
    have hZ : Γ.z (conj t) = (conj (Γ.z t))⁻¹ := by
      simpa only [Preprint.complexReflection,if_neg hno] using congrArg Prod.snd ht
    have he := congrArg (conj : ℂ → ℂ) hZ
    simpa only [conjugateTime,map_inv₀,Complex.conj_conj] using he
  exact meromorphic_nf_eq_of_germ _ _ (meromorphic_nf_on_conjugate_time Γ.z Γ.z_meromorphic)
    (meromorphicNFOn_fun_inv.mpr Γ.z_meromorphic) hlocal

lemma even_fixed_z_unit {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (hq : Even f.q)
    (hfixed : ∀ᶠ t in 𝓝[≠] (0:ℂ), (Γ.u (conj t),Γ.z (conj t)) =
      Preprint.complexReflection f (Γ.u t,Γ.z t)) : ∀ v : ℝ, ‖Γ.z v‖ = 1 := by
  have hglobal := even_fixed_z_conjugate Γ hq hfixed
  have hunit (v : ℝ) (hz : Γ.z v ≠ 0) : ‖Γ.z v‖ = 1 := by
    have he := congrArg norm (congrFun hglobal (v:ℂ))
    simp only [conjugateTime,Complex.conj_ofReal,Complex.norm_conj,norm_inv] at he
    have hn : ‖Γ.z v‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hs := congrArg (fun r : ℝ => r*‖Γ.z v‖) he
    rw [inv_mul_cancel₀ hn] at hs
    nlinarith [norm_nonneg (Γ.z v)]
  have hclosed : IsClosed {v : ℝ | ‖Γ.z v‖ = 1} :=
    (meromorphic_nf_unit_closed Γ.z Γ.z_meromorphic).preimage Complex.continuous_ofReal
  intro v
  apply hclosed.closure_subset
  apply mem_closure_iff_nhds.mpr
  intro V hV
  have hnear : ∀ᶠ r : ℝ in 𝓝[≠] v, Γ.z r ≠ 0 :=
    (ofReal_tendsto_punctured v).eventually ((Γ.torus_dense (v:ℂ)).mono (fun _ h => h.2.1))
  have hV' : ∀ᶠ r : ℝ in 𝓝[≠] v, r ∈ V :=
    (show ∀ᶠ r : ℝ in 𝓝 v, r ∈ V from hV).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hrV,hrZ⟩ := (hV'.and hnear).exists
  exact ⟨r,hrV,hunit r hrZ⟩

lemma even_fixed_multiplier_nonzero {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (hq : Even f.q) (hx : 0 < |x|) (hwa : ∀ v : ℝ, AnalyticAt ℂ Γ.w v)
    (hfixed : ∀ᶠ t in 𝓝[≠] (0:ℂ), (Γ.u (conj t),Γ.z (conj t)) =
      Preprint.complexReflection f (Γ.u t,Γ.z t)) : ∀ v : ℝ, Γ.w v ≠ 0 := by
  intro v hwzero
  have hw1 : Γ.w v ≠ 1 := by rw [hwzero]; norm_num
  obtain ⟨hua,hucontrol⟩ := orbit_control_at Γ v (hwa v) hw1
  have hu : Γ.u v = Complex.I := by rw [hucontrol,hwzero]; simp [control]
  have hzunit := even_fixed_z_unit Γ hq hfixed v
  have hz : Γ.z v ≠ 0 := by intro he; rw [he,norm_zero] at hzunit; norm_num at hzunit
  have hza := meromorphic_nf_analytic_of_ne_zero Γ.z v (Γ.z_meromorphic (mem_univ _)) hz
  have hlevel := (Γ.equation v (by rw [hu]; exact Complex.I_ne_zero) hz hua hza).1
  have hcut := (trace_at_channels f (Γ.z v)).1
  rw [hu,hcut] at hlevel
  have hr := congrArg Complex.re hlevel
  norm_num at hr
  have hx0 : x = 0 := by linarith
  rw [hx0,abs_zero] at hx
  exact (lt_irrefl 0) hx

end HarperSquare.ProveWalk
