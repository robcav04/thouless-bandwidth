import HarperSquare.EdgeSteps.TouchInverseCoordinates
import HarperSquare.ProveEdges.TouchRolle

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Polynomial Filter Set
namespace HarperSquare.EdgeSteps

/-- Differentiating the inverse signed square-root coordinate gives
s'(v(t))/t -> s''(E)/sqrt(abs(s''(E))/2); taking absolute reciprocals
is precisely the positive inverse-slope coefficient in Corollary 9.6(ii). -/
lemma inverse_slope_parameter_limit (p : ℝ[X]) (E : ℝ) (v : ℝ → ℝ)
    (hv0 : v 0 = E) (hder : p.derivative.eval E = 0)
    (hdd : p.derivative.derivative.eval E ≠ 0)
    (hvd : HasDerivAt v (Real.sqrt (|p.derivative.derivative.eval E/4|/2))⁻¹ 0) :
    Tendsto (fun t : ℝ => |t|/|p.derivative.eval (v t)/4|) (𝓝[≠] 0)
      (𝓝 (Real.sqrt (2*|p.derivative.derivative.eval E/4|))⁻¹) := by
  let d := |p.derivative.derivative.eval E/4|
  have hd : 0 < d := abs_pos.mpr (div_ne_zero hdd (by norm_num))
  let k := (p.derivative.derivative.eval E/4)*(Real.sqrt (d/2))⁻¹
  have hcomp : HasDerivAt (fun t => p.derivative.eval (v t)/4) k 0 := by
    simpa only [hv0,Function.comp_def] using
      ((p.derivative.hasDerivAt (v 0)).div_const 4).comp 0 hvd
  have hr : Tendsto (fun t => (p.derivative.eval (v t)/4)/t) (𝓝[≠] (0:ℝ)) (𝓝 k) := by
    convert hcomp.tendsto_slope using 1
    funext t
    simp only [slope_def_field,hv0,hder,zero_div,sub_zero]
  have ha : 0 < Real.sqrt (d/2) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < Real.sqrt (2*d) := Real.sqrt_pos.mpr (by positivity)
  have hab : Real.sqrt (2*d)*Real.sqrt (d/2) = d := by
    have he : (Real.sqrt (2*d)*Real.sqrt (d/2))^2 = d^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*d),Real.sq_sqrt (by positivity : 0 ≤ d/2)]
      ring
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp he with hh|hh
    · exact hh
    · have hp := mul_pos hb ha
      nlinarith
  have hk : |k| = Real.sqrt (2*d) := by
    dsimp [k]
    rw [abs_mul,abs_inv,abs_of_pos ha]
    change d*(Real.sqrt (d/2))⁻¹ = _
    exact (div_eq_iff ha.ne').mpr hab.symm
  have ht := hr.abs.inv₀ (by rw [hk]; exact hb.ne')
  simpa only [hk,d,abs_div,inv_div] using ht

/-- Both real inverse branches meeting at a touch, with their two
positive normalized inverse-slope limits. This is the unnumbered
assertion in the proof of Corollary 9.6(ii), not just the complex germ. -/
theorem real_touch_inverse_slopes (p : ℝ[X]) (s E : ℝ) (hs : s = -1 ∨ s = 1)
    (hlevel : p.eval E = 4*s) (hder : p.derivative.eval E = 0)
    (hcurv : s*p.derivative.derivative.eval E < 0) :
    ∃ em ep : ℝ → ℝ,
      Tendsto em (𝓝[band] s) (𝓝 E) ∧ Tendsto ep (𝓝[band] s) (𝓝 E) ∧
      (∀ᶠ x : ℝ in 𝓝[band] s, em x < E ∧ E < ep x ∧
        p.eval (em x) = 4*x ∧ p.eval (ep x) = 4*x) ∧
      0 < (Real.sqrt (2*|p.derivative.derivative.eval E/4|))⁻¹ ∧
      Tendsto (fun x => Real.sqrt (1-|x|)/|p.derivative.eval (em x)/4|)
        (𝓝[band] s) (𝓝 (Real.sqrt (2*|p.derivative.derivative.eval E/4|))⁻¹) ∧
      Tendsto (fun x => Real.sqrt (1-|x|)/|p.derivative.eval (ep x)/4|)
        (𝓝[band] s) (𝓝 (Real.sqrt (2*|p.derivative.derivative.eval E/4|))⁻¹) := by
  obtain ⟨v,hv0,hvd,hvinv⟩ := quadratic_real_inverse p s E hs hlevel hder hcurv
  have hdd : p.derivative.derivative.eval E ≠ 0 := by
    intro hz; rw [hz,mul_zero] at hcurv; exact lt_irrefl 0 hcurv
  have hd : 0 < |p.derivative.derivative.eval E/4| := abs_pos.mpr (div_ne_zero hdd (by norm_num))
  let r := fun x : ℝ => Real.sqrt (1-|x|)
  have hr : Tendsto r (𝓝[band] s) (𝓝 0) := by
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds.sub (tendsto_id.abs)) : Tendsto (fun x : ℝ => 1-|x|) (𝓝 s) (𝓝 (1-|s|)))
    have hsabs : |s| = 1 := by rcases hs with rfl|rfl <;> norm_num
    simpa only [r,Function.comp_def,hsabs,sub_self,Real.sqrt_zero] using ht.mono_left nhdsWithin_le_nhds
  have hrpos : ∀ᶠ x : ℝ in 𝓝[band] s, 0 < r x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.sqrt_pos.mpr (by have := abs_lt.mpr hx; linarith)
  have hside : ∀ᶠ x : ℝ in 𝓝[band] s, s*|x| = x := by
    rcases hs with rfl|rfl
    · filter_upwards [show Iio (0:ℝ) ∈ 𝓝[band] (-1:ℝ) from
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1:ℝ) < 0))] with x hx
      rw [abs_of_neg hx]; ring
    · filter_upwards [show Ioi (0:ℝ) ∈ 𝓝[band] (1:ℝ) from
        nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx
      rw [abs_of_pos hx,one_mul]
  have hbase := inverse_slope_parameter_limit p E v hv0 hder hdd hvd
  have hbranch (a : ℝ) (ha : a = -1 ∨ a = 1) :
      Tendsto (fun x => v (a*r x)) (𝓝[band] s) (𝓝 E) ∧
      (∀ᶠ x : ℝ in 𝓝[band] s, p.eval (v (a*r x)) = 4*x ∧ 0 < a*(v (a*r x)-E)) ∧
      Tendsto (fun x => r x/|p.derivative.eval (v (a*r x))/4|) (𝓝[band] s)
        (𝓝 (Real.sqrt (2*|p.derivative.derivative.eval E/4|))⁻¹) := by
    have ha0 : a ≠ 0 := by rcases ha with rfl|rfl <;> norm_num
    have haabs : |a| = 1 := by rcases ha with rfl|rfl <;> norm_num
    have hasq : a^2 = 1 := by rcases ha with rfl|rfl <;> norm_num
    have ht : Tendsto (fun x => a*r x) (𝓝[band] s) (𝓝 0) := by simpa using hr.const_mul a
    have htn : Tendsto (fun x => a*r x) (𝓝[band] s) (𝓝[≠] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩
      filter_upwards [hrpos] with x hx
      exact mul_ne_zero ha0 hx.ne'
    refine ⟨?_,?_,?_⟩
    · simpa only [Function.comp_def,hv0] using hvd.continuousAt.tendsto.comp ht
    · filter_upwards [ht.eventually hvinv,hrpos,hside,self_mem_nhdsWithin] with x hx hxr hxs hxb
      have hsq : (a*r x)^2 = 1-|x| := by
        dsimp [r]
        rw [mul_pow,hasq,one_mul,Real.sq_sqrt (by have := abs_lt.mpr hxb; linarith)]
      refine ⟨?_,?_⟩
      · rw [hx.1,hsq]
        nlinarith
      · rcases ha with rfl|rfl
        · have hh := hx.2.2 (by linarith : -1*r x < 0)
          nlinarith
        · have hh := hx.2.1 (by simpa using hxr : 0 < 1*r x)
          nlinarith
    · have ht' := hbase.comp htn
      simpa only [r,Function.comp_def,abs_mul,haabs,one_mul,abs_of_nonneg (Real.sqrt_nonneg _)] using ht'
  obtain ⟨hm,hmnear,hmlim⟩ := hbranch (-1) (Or.inl rfl)
  obtain ⟨hp,hpnear,hplim⟩ := hbranch 1 (Or.inr rfl)
  refine ⟨fun x => v (-1*r x),fun x => v (1*r x),hm,hp,?_,by positivity,hmlim,hplim⟩
  filter_upwards [hmnear,hpnear] with x hx hy
  exact ⟨by linarith [hx.2],by linarith [hy.2],hx.1,hy.1⟩

/-- Convert an inverse-slope limit for s=P/4 to its root weight q/abs(P').
This is the normalization of the two contributions to g in Corollary 9.6(ii). -/
lemma rootWeight_inverse_slope_limit (f : Flux) (b : ℝ → ℝ) (s C : ℝ)
    (h : Tendsto (fun x => Real.sqrt (1-|x|)/|(P f).derivative.eval (b x)/4|)
      (𝓝[band] s) (𝓝 C)) :
    Tendsto (fun x => Real.sqrt (1-|x|)*rootWeight f (b x))
      (𝓝[band] s) (𝓝 ((f.q:ℝ)/4*C)) := by
  have ht := h.const_mul ((f.q:ℝ)/4)
  convert ht using 1
  funext x
  rw [rootWeight,abs_div,show |(4:ℝ)| = 4 by norm_num]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

end HarperSquare.EdgeSteps
