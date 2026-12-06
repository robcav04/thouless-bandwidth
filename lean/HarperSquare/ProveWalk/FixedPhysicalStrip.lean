import HarperSquare.ProveWalk.NearestPhysicalHeight
import HarperSquare.ProveWalk.OrbitRealDisk
import HarperSquare.ProveWalk.FixedOrbitReflection
import Mathlib.Analysis.Convex.Topology

/-! Proposition 7.3 Step 2: the physical horizontal
heights form a nonempty closed symmetric set missing zero. Its nearest
positive height bounds an open strip on which the multiplier is analytic
and strictly inside the disk. -/
set_option autoImplicit false
noncomputable section
open scoped Topology ComplexConjugate
open Set Filter
namespace HarperSquare.ProveWalk

lemma fixed_multiplier_conj_norm {f : Flux} {x : ℝ} (Γ : Preprint.CompleteLevelOrbit f x)
    (hfixed : ∀ᶠ t in 𝓝[≠] (0:ℂ), (Γ.u (conj t),Γ.z (conj t)) =
      Preprint.complexReflection f (Γ.u t,Γ.z t)) (t : ℂ) :
    ‖Γ.w (conj t)‖ = ‖Γ.w t‖ := by
  have he := congrArg norm (congrFun (fixed_multiplier_global Γ hfixed) t)
  by_cases ho : Odd f.q
  · simpa only [conjugateTime,Complex.norm_conj,norm_mul,reflectionSign,if_pos ho,norm_neg,norm_one,one_mul] using he
  · simpa only [conjugateTime,Complex.norm_conj,norm_mul,reflectionSign,if_neg ho,norm_one,one_mul] using he

lemma unit_time_imaginary_axis {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x| < 1) (s : ℂ) (hs : ‖Γ.w s‖ = 1) :
    ‖Γ.w ((s.im:ℂ)*Complex.I)‖ = 1 := by
  have h := unit_time_physical_line C Γ hx s hs (-s.re)
  have he : s+((-s.re:ℝ):ℂ) = (s.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  simpa only [he] using h

lemma fixed_physical_strip {f : Flux} {x : ℝ} (C : PhysicalCircuitData f x)
    (Γ : Preprint.CompleteLevelOrbit f x) (hx : |x| < 1)
    (ha0 : AnalyticAt ℂ Γ.w 0) (hd0 : ‖Γ.w 0‖ < 1)
    (hfixed : ∀ᶠ t in 𝓝[≠] (0:ℂ), (Γ.u (conj t),Γ.z (conj t)) =
      Preprint.complexReflection f (Γ.u t,Γ.z t))
    (hhit : ∃ s : ℂ, ‖Γ.w s‖ = 1) :
    ∃ h : ℝ, 0 < h ∧ (∀ v : ℝ, ‖Γ.w ((v:ℂ)+(h:ℂ)*Complex.I)‖ = 1) ∧
      (∀ v : ℝ, ‖Γ.w ((v:ℂ)-(h:ℂ)*Complex.I)‖ = 1) ∧
      ∀ t : ℂ, |t.im| < h → AnalyticAt ℂ Γ.w t ∧ ‖Γ.w t‖ < 1 := by
  let H : Set ℝ := {y | ‖Γ.w ((y:ℂ)*Complex.I)‖ = 1}
  have hHclosed : IsClosed H := (meromorphic_nf_unit_closed Γ.w Γ.w_meromorphic).preimage
    (Complex.continuous_ofReal.mul continuous_const)
  have hHsym : ∀ y ∈ H, -y ∈ H := by
    intro y hy
    have he := fixed_multiplier_conj_norm Γ hfixed ((y:ℂ)*Complex.I)
    have hc : conj ((y:ℂ)*Complex.I) = ((-y:ℝ):ℂ)*Complex.I := by simp
    change ‖Γ.w (((-y:ℝ):ℂ)*Complex.I)‖ = 1
    rw [← hc,he]
    exact hy
  have hHne : H.Nonempty := by
    obtain ⟨s,hs⟩ := hhit
    exact ⟨s.im,unit_time_imaginary_axis C Γ hx s hs⟩
  have hHzero : (0:ℝ) ∉ H := by
    intro he
    have h0 : ‖Γ.w 0‖ = 1 := by simpa only [H,mem_setOf_eq,Complex.ofReal_zero,zero_mul] using he
    exact (ne_of_lt hd0) h0
  obtain ⟨h,hpos,hh,hmh,hmin⟩ := nearest_symmetric_closed_height H hHclosed hHsym hHne hHzero
  have hUpper : ∀ v : ℝ, ‖Γ.w ((v:ℂ)+(h:ℂ)*Complex.I)‖ = 1 := by
    intro v
    simpa only [add_comm] using unit_time_physical_line C Γ hx ((h:ℂ)*Complex.I) hh v
  have hLower : ∀ v : ℝ, ‖Γ.w ((v:ℂ)-(h:ℂ)*Complex.I)‖ = 1 := by
    intro v
    have ht := unit_time_physical_line C Γ hx (((-h:ℝ):ℂ)*Complex.I) hmh v
    simpa only [Complex.ofReal_neg,neg_mul,add_comm,sub_eq_add_neg] using ht
  let S : Set ℂ := Complex.im ⁻¹' Ioo (-h) h
  have hS : IsPreconnected S :=
    ((convex_Ioo (-h) h).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  have h0S : (0:ℂ) ∈ S := by change -h < (0:ℂ).im ∧ (0:ℂ).im < h; simp only [Complex.zero_im]; constructor <;> linarith
  have hno : ∀ t ∈ S, ‖Γ.w t‖ ≠ 1 := by
    intro t ht he
    have hy : t.im ∈ H := unit_time_imaginary_axis C Γ hx t he
    have hl := hmin t.im hy
    have ht' : -h < t.im ∧ t.im < h := ht
    exact not_lt_of_ge hl (abs_lt.mpr ht')
  have hdisk := meromorphic_disk_on_preconnected Γ.w Γ.w_meromorphic S hS 0 h0S ha0 hd0 hno
  refine ⟨h,hpos,hUpper,hLower,?_⟩
  intro t ht
  exact hdisk t (abs_lt.mp ht)

end HarperSquare.ProveWalk
