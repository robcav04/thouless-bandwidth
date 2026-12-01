import HarperSquare.ProveWalk.ReflectionMultiplier
import HarperSquare.ProveWalk.MeromorphicDiskCrossing

/-! Proposition 7.3 Step 2: extend the supplied reflection
identity by meromorphic continuation, obtain the parity axis of w,
and apply Liouville to reach a unit-circle point in complex time. -/
set_option autoImplicit false
noncomputable section
open scoped Topology ComplexConjugate
open Set Filter
namespace HarperSquare.ProveWalk

lemma reflection_sign_conj (f : Flux) : conj (reflectionSign f) = reflectionSign f := by
  unfold reflectionSign
  split_ifs <;> simp

lemma fixed_multiplier_germ {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (hfixed : ∀ᶠ t in 𝓝[≠] (0:ℂ), (Γ.u (conj t),Γ.z (conj t)) =
      Preprint.complexReflection f (Γ.u t,Γ.z t)) :
    (fun t => Γ.w (conj t)) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => reflectionSign f*conj (Γ.w t)) := by
  filter_upwards [Γ.torus_dense 0,conj_tendsto_punctured_zero.eventually (Γ.torus_dense 0),hfixed]
    with t ht htc htf
  rw [Γ.multiplier (conj t) htc.2.2.2.1 htc.2.2.1,
    Γ.multiplier t ht.2.2.2.1 ht.2.2.1]
  have he : Γ.u (conj t) = (Preprint.complexReflection f (Γ.u t,Γ.z t)).1 := congrArg Prod.fst htf
  rw [he]
  exact layerMultiplier_complexReflection f (Γ.u t) (Γ.z t) ht.1 ht.2.2.1

lemma fixed_multiplier_global {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (hfixed : ∀ᶠ t in 𝓝[≠] (0:ℂ), (Γ.u (conj t),Γ.z (conj t)) =
      Preprint.complexReflection f (Γ.u t,Γ.z t)) :
    conjugateTime Γ.w = (fun t => reflectionSign f*Γ.w t) := by
  have hlocal : conjugateTime Γ.w =ᶠ[𝓝[≠] (0:ℂ)] (fun t => reflectionSign f*Γ.w t) := by
    filter_upwards [fixed_multiplier_germ Γ hfixed] with t ht
    have h := congrArg (conj : ℂ → ℂ) ht
    simpa only [conjugateTime,map_mul,reflection_sign_conj,Complex.conj_conj] using h
  have hscale : MeromorphicNFOn (fun t => reflectionSign f*Γ.w t) univ := by
    have h := (meromorphicNFOn_const_smul_iff_meromorphicNFOn (f := Γ.w) (U := univ)
      (s := reflectionSign f) (reflection_sign_ne_zero f)).mpr Γ.w_meromorphic
    simpa only [Pi.smul_apply,Pi.smul_apply',smul_eq_mul] using! h
  exact meromorphic_nf_eq_of_germ (conjugateTime Γ.w) _
    (meromorphic_nf_on_conjugate_time Γ.w Γ.w_meromorphic) hscale hlocal

lemma fixed_multiplier_axes {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (hfixed : ∀ᶠ t in 𝓝[≠] (0:ℂ), (Γ.u (conj t),Γ.z (conj t)) =
      Preprint.complexReflection f (Γ.u t,Γ.z t)) :
    (Odd f.q → ∀ v : ℝ, (Γ.w v).re = 0) ∧
      (Even f.q → ∀ v : ℝ, (Γ.w v).im = 0) := by
  have h := fixed_multiplier_global Γ hfixed
  constructor
  · intro ho v
    have he := congrArg Complex.re (congrFun h (v:ℂ))
    simp only [conjugateTime,Complex.conj_ofReal,Complex.conj_re,reflectionSign,if_pos ho,
      neg_one_mul,Complex.neg_re] at he
    linarith
  · intro heven v
    have hno : ¬ Odd f.q := by
      rintro ⟨b,hb⟩
      obtain ⟨a,ha⟩ := heven
      omega
    have he := congrArg Complex.im (congrFun h (v:ℂ))
    simp only [conjugateTime,Complex.conj_ofReal,Complex.conj_im,reflectionSign,if_neg hno,
      one_mul] at he
    linarith

lemma fixed_complete_meets_unit_circle {f : Flux} {x : ℝ} (g : Preprint.LevelGerm f x)
    (hg : Preprint.FixedGerm g) (Γ : Preprint.CompleteLevelOrbit f x)
    (hΓu : Γ.u =ᶠ[𝓝[≠] (0:ℂ)] g.u) (hΓz : Γ.z =ᶠ[𝓝[≠] (0:ℂ)] g.z) :
    ∃ t : ℂ, ‖Γ.w t‖ = 1 := by
  have h := complete_fixed_initial g hg Γ hΓu hΓz
  exact meromorphic_disk_crossing Γ.w Γ.w_meromorphic Γ.nonconstant h.2.2.2.1 h.2.2.2.2.1

end HarperSquare.ProveWalk

