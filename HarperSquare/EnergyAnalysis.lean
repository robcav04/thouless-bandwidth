import HarperSquare.EnergyAlgebra
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.FieldTheory.Separable
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Convex.Deriv
noncomputable section
open Polynomial Filter Set
open scoped Topology
namespace HarperSquare
theorem roots_exhausted (p : ℝ[X]) (hp : p ≠ 0) (n : ℕ)
    (hd : p.natDegree = n) (c : Fin n ↪o ℝ) (hc : ∀ i, p.eval (c i) = 0) :
    p.roots.toFinset = Finset.univ.image c ∧ p.Splits ∧ p.Separable := by
  classical
  let s := Finset.univ.image c
  have hs : s.card = n := by simp [s, Finset.card_image_of_injective _ c.injective]
  have hsub : s ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    simpa only [Multiset.mem_toFinset, Polynomial.mem_roots hp, IsRoot] using hc i
  have hle := Finset.card_le_card hsub
  have hle' := p.roots.toFinset_card_le
  have hle'' := Polynomial.card_roots' p
  have hcard : p.roots.card = n := by omega
  have hcard' : p.roots.toFinset.card = p.roots.card := by omega
  have hsplit : p.Splits := splits_iff_card_roots.mpr (hcard.trans hd.symm)
  refine ⟨(Finset.eq_of_subset_of_card_le hsub (by omega)).symm, hsplit, ?_⟩
  exact (nodup_roots_iff_of_splits hp hsplit).mp
    (Multiset.toFinset_card_eq_card_iff_nodup.mp hcard')

/-- The q-1 Rolle zeros occupy the successive gaps, are simple, and exhaust P'. -/
theorem rolle_count_of_roots (f : Flux) (hdeg : (P f).natDegree = f.q)
    (hsimple : (levelRoots f 0).card = f.q ∧ ∀ e ∈ levelRoots f 0,
      (P f).eval e = 4*0 ∧ (P f).derivative.eval e ≠ 0) :
    ∃ e : Fin f.q ↪o ℝ, (∀ i, (P f).eval (e i) = 0) ∧
    ∃ c : Fin (f.q-1) ↪o ℝ,
      (∀ i, e ⟨i.val, by have := i.isLt; omega⟩ < c i ∧
        c i < e ⟨i.val+1, by have := i.isLt; omega⟩) ∧
      (∀ E, (P f).derivative.eval E = 0 ↔ E ∈ Set.range c) ∧
      (∀ i, (P f).derivative.derivative.eval (c i) ≠ 0) ∧
      (P f).derivative.natDegree = f.q-1 ∧ (P f).derivative.Splits := by
  classical
  have h0 : (0:ℝ) ∈ band := by constructor <;> norm_num
  have hroots := hsimple
  let e := (levelRoots f 0).orderEmbOfFin hroots.1
  have he : ∀ i, (P f).eval (e i) = 0 := by
    intro i
    have h := (hroots.2 _ ((levelRoots f 0).orderEmbOfFin_mem hroots.1 i)).1
    simpa using h
  let l : Fin (f.q-1) → Fin f.q := fun i => ⟨i.val, by have := i.isLt; omega⟩
  let r : Fin (f.q-1) → Fin f.q := fun i => ⟨i.val+1, by have := i.isLt; omega⟩
  have hrolle : ∀ i : Fin (f.q-1), ∃ c ∈ Ioo (e (l i)) (e (r i)),
      (P f).derivative.eval c = 0 := by
    intro i
    apply exists_hasDerivAt_eq_zero (e.strictMono (by simp [l, r]))
      (P f).continuous.continuousOn ((he _).trans (he _).symm)
    intro x _
    exact (P f).hasDerivAt x
  choose c hc hcroot using hrolle
  have hmono : StrictMono c := by
    intro i j hij
    have hle : r i ≤ l j := by simpa [r, l] using Nat.add_one_le_iff.mpr hij
    exact (hc i).2.trans_le ((e.monotone hle).trans (hc j).1.le)
  let ce : Fin (f.q-1) ↪o ℝ := OrderEmbedding.ofStrictMono c hmono
  have hpd : (P f).derivative.natDegree = f.q-1 := by
    rw [natDegree_derivative, hdeg]
  have hpn : (P f).derivative ≠ 0 := derivative_ne_zero.mpr (by
    rw [hdeg]
    exact Nat.ne_of_gt f.q_pos)
  have hex := roots_exhausted (P f).derivative hpn (f.q-1) hpd ce hcroot
  refine ⟨e, he, ce, hc, ?_, ?_, hpd, hex.2.1⟩
  · intro E
    rw [← Polynomial.IsRoot, ← Polynomial.mem_roots hpn,
      ← Multiset.mem_toFinset, hex.1]
    simp
  · intro i
    change (P f).derivative.derivative.eval (c i) ≠ 0
    simpa using hex.2.2.eval₂_derivative_ne_zero (RingHom.id ℝ) (hcroot i)
theorem log_polynomial_second (p : ℝ[X]) (hp : p ≠ 0) (hs : p.Splits)
    (hsep : p.Separable) (E : ℝ) (hE : p.eval E ≠ 0) :
    deriv (deriv (fun y => Real.log |p.eval y|)) E =
      -∑ z ∈ p.roots.toFinset, ((E-z)^2)⁻¹ := by
  classical
  have hne : ∀ᶠ y in 𝓝 E, p.eval y ≠ 0 := p.continuous.continuousAt.eventually_ne hE
  have hlog : deriv (fun y => Real.log |p.eval y|) =ᶠ[𝓝 E]
      (fun y => ∑ z ∈ p.roots.toFinset, (y-z)⁻¹) := by
    filter_upwards [hne] with y hy
    simp only [Real.log_abs]
    rw [((p.hasDerivAt y).log hy).deriv, hs.eval_derivative_div_eval_of_ne_zero hy]
    simp only [Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots hsep), one_div]
  rw [hlog.deriv_eq]
  have hz : ∀ z ∈ p.roots.toFinset, E-z ≠ 0 := by
    intro z hzz hz
    apply hE
    rw [sub_eq_zero.mp hz]
    exact (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hzz)
  have hd := HasDerivAt.fun_sum (u := p.roots.toFinset)
    (fun z hzz => ((hasDerivAt_id E).sub_const z).inv (hz z hzz))
  simpa [neg_div, one_div, Finset.sum_neg_distrib] using hd.deriv

theorem log_polynomial_concavity (p : ℝ[X]) (hp : p ≠ 0) (hs : p.Splits)
    (hsep : p.Separable) (E : ℝ) (hE : p.eval E ≠ 0) :
    deriv (deriv (fun y => Real.log |p.eval y|)) E ≤ 0 := by
  rw [log_polynomial_second p hp hs hsep E hE]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun z _ => inv_nonneg.mpr (sq_nonneg _))
def pathLogDerivative (f : Flux) (E : ℝ) : ℝ := Real.log |(P f).derivative.eval E|
theorem path_log_concavity_of_roots (f : Flux) (hdeg : (P f).natDegree = f.q)
    (hsimple : (levelRoots f 0).card = f.q ∧ ∀ e ∈ levelRoots f 0,
      (P f).eval e = 4*0 ∧ (P f).derivative.eval e ≠ 0)
    (E : ℝ) (hE : (P f).derivative.eval E ≠ 0) :
    deriv (deriv (pathLogDerivative f)) E ≤ 0 := by
  obtain ⟨e, he, c, hgap, hr, hcsimple, hpd, hsplit⟩ := rolle_count_of_roots f hdeg hsimple
  have hp : (P f).derivative ≠ 0 := derivative_ne_zero.mpr (by
    rw [hdeg]
    exact Nat.ne_of_gt f.q_pos)
  have hex := roots_exhausted (P f).derivative hp (f.q-1) hpd c
    (fun i => (hr _).mpr ⟨i, rfl⟩)
  exact log_polynomial_concavity (P f).derivative hp hsplit hex.2.2 E hE
theorem prop1_inverse_branch_regular (f : Flux) (e : ℝ → ℝ) (x : ℝ)
    (he : DifferentiableAt ℝ e x)
    (hl : (fun y => (P f).eval (e y)) =ᶠ[𝓝 x] (fun y => 4*y)) :
    (P f).derivative.eval (e x) ≠ 0 := by
  have hd := HasDerivAt.comp x ((P f).hasDerivAt (e x)) he.hasDerivAt
  have heq := (hd.congr_of_eventuallyEq hl.symm).unique
    ((hasDerivAt_id x).const_mul (4:ℝ))
  intro hz
  simp [hz] at heq

theorem prop1_inverse_branch_first (f : Flux) (e : ℝ → ℝ) (x : ℝ)
    (he : DifferentiableAt ℝ e x)
    (hl : (fun y => (P f).eval (e y)) =ᶠ[𝓝 x] (fun y => 4*y)) :
    deriv e x = 4/(P f).derivative.eval (e x) := by
  have hd := HasDerivAt.comp x ((P f).hasDerivAt (e x)) he.hasDerivAt
  have heq := (hd.congr_of_eventuallyEq hl.symm).unique
    ((hasDerivAt_id x).const_mul (4:ℝ))
  apply (eq_div_iff (prop1_inverse_branch_regular f e x he hl)).mpr
  simpa [mul_comm] using heq

theorem pathLogDerivative_first (f : Flux) (E : ℝ)
    (hE : (P f).derivative.eval E ≠ 0) :
    HasDerivAt (pathLogDerivative f)
      ((P f).derivative.derivative.eval E/(P f).derivative.eval E) E := by
  unfold pathLogDerivative
  simpa only [Real.log_abs] using ((P f).derivative.hasDerivAt E).log hE

theorem prop1_inverse_branch_second (f : Flux) (e : ℝ → ℝ) (x : ℝ)
    (he : AnalyticAt ℝ e x)
    (hl : (fun y => (P f).eval (e y)) =ᶠ[𝓝 x] (fun y => 4*y)) :
    deriv (deriv e) x = -(deriv e x)^2 * deriv (pathLogDerivative f) (e x) := by
  have hreg := prop1_inverse_branch_regular f e x he.differentiableAt hl
  have hder : deriv e =ᶠ[𝓝 x] (fun y => 4/(P f).derivative.eval (e y)) := by
    filter_upwards [he.eventually_analyticAt, hl.eventuallyEq_nhds] with y hy hly
    exact prop1_inverse_branch_first f e y hy.differentiableAt hly
  have hd := HasDerivAt.comp x ((P f).derivative.hasDerivAt (e x)) he.differentiableAt.hasDerivAt
  have hfract := (hasDerivAt_const x (4:ℝ)).div hd hreg
  change HasDerivAt (fun y => 4/(P f).derivative.eval (e y))
    ((0*(P f).derivative.eval (e x)-4*((P f).derivative.derivative.eval (e x)*deriv e x))/
      ((P f).derivative.eval (e x))^2) x at hfract
  rw [hder.deriv_eq, hfract.deriv, (pathLogDerivative_first f (e x) hreg).deriv,
    prop1_inverse_branch_first f e x he.differentiableAt hl]
  field_simp [hreg]
  ring
theorem pathLogDerivative_analytic (f : Flux) (E : ℝ)
    (hE : (P f).derivative.eval E ≠ 0) : AnalyticAt ℝ (pathLogDerivative f) E := by
  have ha : AnalyticAt ℝ (fun y => (P f).derivative.eval y) E :=
    analyticAt_id.aeval_polynomial _
  rcases hE.lt_or_gt with hn | hp
  · have heq : (fun y => Real.log (-(P f).derivative.eval y)) =ᶠ[𝓝 E]
        pathLogDerivative f := by
      filter_upwards [(P f).derivative.continuous.continuousAt.eventually_lt_const hn]
        with y hy
      simp [pathLogDerivative, abs_of_neg hy]
    exact (ha.neg.log (neg_pos.mpr hn)).congr heq
  · have heq : (fun y => Real.log ((P f).derivative.eval y)) =ᶠ[𝓝 E]
        pathLogDerivative f := by
      filter_upwards [(P f).derivative.continuous.continuousAt.eventually_const_lt hp]
        with y hy
      simp [pathLogDerivative, abs_of_pos hy]
    exact (ha.log hp).congr heq

theorem rootWeight_exp (f : Flux) (E : ℝ) (hE : (P f).derivative.eval E ≠ 0) :
    rootWeight f E = (f.q:ℝ)*Real.exp (-pathLogDerivative f E) := by
  rw [pathLogDerivative, Real.exp_neg, Real.exp_log (abs_pos.mpr hE)]
  rfl

theorem rootWeight_branch_first (f : Flux) (e : ℝ → ℝ) (x : ℝ)
    (he : AnalyticAt ℝ e x) (hreg : (P f).derivative.eval (e x) ≠ 0) :
    HasDerivAt (fun y => rootWeight f (e y))
      (-rootWeight f (e x)*deriv (pathLogDerivative f) (e x)*deriv e x) x := by
  have hL := pathLogDerivative_analytic f (e x) hreg
  have hd := (((hL.differentiableAt.hasDerivAt).comp x he.differentiableAt.hasDerivAt).neg.exp).const_mul (f.q:ℝ)
  have hne : ∀ᶠ y in 𝓝 x, (P f).derivative.eval (e y) ≠ 0 :=
    ((P f).derivative.continuous.continuousAt.comp he.continuousAt).eventually_ne hreg
  have hrepr : (fun y => rootWeight f (e y)) =ᶠ[𝓝 x]
      (fun y => (f.q:ℝ)*Real.exp (-pathLogDerivative f (e y))) :=
    hne.mono fun y hy => rootWeight_exp f (e y) hy
  have hd' := hd.congr_of_eventuallyEq hrepr
  convert hd' using 1
  rw [rootWeight_exp f (e x) hreg]
  change -( (f.q:ℝ)*Real.exp (-pathLogDerivative f (e x))) *
      deriv (pathLogDerivative f) (e x)*deriv e x =
    (f.q:ℝ)*(Real.exp (-pathLogDerivative f (e x)) *
      -(deriv (pathLogDerivative f) (e x)*deriv e x))
  ring

/-- The differentiated weight formula used in Lemma 2.2, proof Step 3. -/
theorem prop1_inverse_weight_second (f : Flux) (e : ℝ → ℝ) (x : ℝ)
    (he : AnalyticAt ℝ e x)
    (hl : (fun y => (P f).eval (e y)) =ᶠ[𝓝 x] (fun y => 4*y)) :
    deriv (deriv (fun y => rootWeight f (e y))) x =
      rootWeight f (e x)*(deriv e x)^2 *
        (2*(deriv (pathLogDerivative f) (e x))^2 -
          deriv (deriv (pathLogDerivative f)) (e x)) := by
  have hreg := prop1_inverse_branch_regular f e x he.differentiableAt hl
  have hL := pathLogDerivative_analytic f (e x) hreg
  have hne : ∀ᶠ y in 𝓝 x, (P f).derivative.eval (e y) ≠ 0 :=
    ((P f).derivative.continuous.continuousAt.comp he.continuousAt).eventually_ne hreg
  have hfirst : deriv (fun y => rootWeight f (e y)) =ᶠ[𝓝 x]
      (fun y => -rootWeight f (e y)*deriv (pathLogDerivative f) (e y)*deriv e y) := by
    filter_upwards [hne, he.eventually_analyticAt] with y hy hay
    exact (rootWeight_branch_first f e y hay hy).deriv
  have hw := rootWeight_branch_first f e x he hreg
  have hLd := hL.deriv.differentiableAt.hasDerivAt.comp x he.differentiableAt.hasDerivAt
  have hd := (hw.neg.mul hLd).mul he.deriv.differentiableAt.hasDerivAt
  change HasDerivAt (fun y => -rootWeight f (e y)*deriv (pathLogDerivative f) (e y)*deriv e y)
    ((-(-rootWeight f (e x)*deriv (pathLogDerivative f) (e x)*deriv e x)*deriv (pathLogDerivative f) (e x) +
      -rootWeight f (e x)*(deriv (deriv (pathLogDerivative f)) (e x)*deriv e x))*deriv e x +
        -rootWeight f (e x)*deriv (pathLogDerivative f) (e x)*deriv (deriv e) x) x at hd
  rw [hfirst.deriv_eq, hd.deriv, prop1_inverse_branch_second f e x he hl]
  ring

theorem inverse_weight_convex_of_roots (f : Flux) (hdeg : (P f).natDegree = f.q)
    (hsimple : (levelRoots f 0).card = f.q ∧ ∀ e ∈ levelRoots f 0,
      (P f).eval e = 4*0 ∧ (P f).derivative.eval e ≠ 0) (e : ℝ → ℝ) (x : ℝ)
    (he : AnalyticAt ℝ e x)
    (hl : (fun y => (P f).eval (e y)) =ᶠ[𝓝 x] (fun y => 4*y)) :
    0 ≤ deriv (deriv (fun y => rootWeight f (e y))) x := by
  rw [prop1_inverse_weight_second f e x he hl]
  have hreg := prop1_inverse_branch_regular f e x he.differentiableAt hl
  have hL := path_log_concavity_of_roots f hdeg hsimple (e x) hreg
  have hw : 0 ≤ rootWeight f (e x) := div_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  exact mul_nonneg (mul_nonneg hw (sq_nonneg _)) (by nlinarith [sq_nonneg (deriv (pathLogDerivative f) (e x))])
theorem energy_mem_levelRoots_iff (f : Flux) (hdeg : (P f).natDegree = f.q) (x e : ℝ) :
    e ∈ levelRoots f x ↔ (P f).eval e = 4*x := by
  have hn : P f - C (4*x) ≠ 0 := by
    intro h
    have hh := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    rw [hdeg, natDegree_C] at hh
    exact (Nat.ne_of_gt f.q_pos) hh
  simp only [levelRoots, Multiset.mem_toFinset, Polynomial.mem_roots hn,
    Polynomial.IsRoot, eval_sub, eval_C, sub_eq_zero]
theorem energy_local_inverse (f : Flux) (x E : ℝ) (hE : (P f).eval E = 4*x)
    (hd : (P f).derivative.eval E ≠ 0) :
    ∃ e : ℝ → ℝ, e x = E ∧ AnalyticAt ℝ e x ∧
      (fun y => (P f).eval (e y)) =ᶠ[𝓝 x] (fun y => 4*y) := by
  have ha : AnalyticAt ℝ (fun E => (P f).eval E) E := analyticAt_id.aeval_polynomial _
  have hd' : deriv (fun E => (P f).eval E) E ≠ 0 := by simpa using hd
  let inv := ha.hasStrictDerivAt.localInverse _ _ _ hd'
  have hinit : inv ((P f).eval E) = E :=
    (ha.hasStrictDerivAt.eventually_left_inverse hd').self_of_nhds
  have hai : AnalyticAt ℝ inv (4*x) := by
    rw [← hE]
    exact ha.analyticAt_localInverse hd'
  have hright : ∀ᶠ t in 𝓝 (4*x), (P f).eval (inv t) = t := by
    rw [← hE]
    exact ha.hasStrictDerivAt.eventually_right_inverse hd'
  refine ⟨fun y => inv (4*y), ?_, hai.comp (analyticAt_const.mul analyticAt_id), ?_⟩
  · change inv (4*x) = E
    rw [← hE, hinit]
  · have ht : Tendsto (fun y : ℝ => 4*y) (𝓝 x) (𝓝 (4*x)) :=
      (continuous_const.mul continuous_id).continuousAt
    exact ht.eventually hright

theorem rootWeight_analytic (f : Flux) (E : ℝ) (hE : (P f).derivative.eval E ≠ 0) :
    AnalyticAt ℝ (rootWeight f) E := by
  have ha : AnalyticAt ℝ (fun y => (P f).derivative.eval y) E :=
    analyticAt_id.aeval_polynomial _
  rcases hE.lt_or_gt with hn | hp
  · have heq : (fun y => (f.q:ℝ)/(-(P f).derivative.eval y)) =ᶠ[𝓝 E]
        rootWeight f := by
      filter_upwards [(P f).derivative.continuous.continuousAt.eventually_lt_const hn]
        with y hy
      simp [rootWeight, abs_of_neg hy]
    exact (analyticAt_const.div ha.neg (neg_ne_zero.mpr hE)).congr heq
  · have heq : (fun y => (f.q:ℝ)/(P f).derivative.eval y) =ᶠ[𝓝 E]
        rootWeight f := by
      filter_upwards [(P f).derivative.continuous.continuousAt.eventually_const_lt hp]
        with y hy
      simp [rootWeight, abs_of_pos hy]
    exact (analyticAt_const.div ha hE).congr heq

theorem density_local_branches (f : Flux) (hdeg : (P f).natDegree = f.q)
    (hroots : ∀ y ∈ band, (levelRoots f y).card = f.q ∧ ∀ e ∈ levelRoots f y,
      (P f).eval e = 4*y ∧ (P f).derivative.eval e ≠ 0) (x : ℝ) (hx : x ∈ band) :
    ∃ b : (levelRoots f x) → ℝ → ℝ,
      (∀ i, b i x = i.val) ∧ (∀ i, AnalyticAt ℝ (b i) x) ∧
      (∀ i, (fun y => (P f).eval (b i y)) =ᶠ[𝓝 x] (fun y => 4*y)) ∧
      (g f) =ᶠ[𝓝 x] (fun y => ∑ i, rootWeight f (b i y)) := by
  classical
  have hb : ∀ i : levelRoots f x, ∃ e : ℝ → ℝ, e x = i.val ∧ AnalyticAt ℝ e x ∧
      (fun y => (P f).eval (e y)) =ᶠ[𝓝 x] (fun y => 4*y) := by
    intro i
    have hi := (hroots x hx).2 _ i.property
    exact energy_local_inverse f x i.val hi.1 hi.2
  choose b hb0 hba hbl using hb
  have hpair : ∀ i j : levelRoots f x, ∀ᶠ y in 𝓝 x, b i y = b j y → i = j := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have hne : b i x ≠ b j x := by
      rw [hb0 i, hb0 j]
      exact fun h => hij (Subtype.ext h)
    exact (((hba i).continuousAt.ne_iff_eventually_ne (hba j).continuousAt).mp hne).mono
      fun _ hy h => False.elim (hy h)
  have hinj : ∀ᶠ y in 𝓝 x, Function.Injective (fun i => b i y) :=
    (eventually_all.mpr fun i => eventually_all.mpr (hpair i)).mono fun _ hy i j hij => hy i j hij
  refine ⟨b, hb0, hba, hbl, ?_⟩
  filter_upwards [hinj, eventually_all.mpr hbl, isOpen_Ioo.mem_nhds hx] with y hy hl hyband
  have hsub : Finset.univ.image (fun i => b i y) ⊆ levelRoots f y := by
    intro E hmem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    exact (energy_mem_levelRoots_iff f hdeg y _).mpr (hl i)
  have hc : (Finset.univ.image (fun i => b i y)).card = f.q := by
    rw [Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_coe]
    exact (hroots x hx).1
  have hset : levelRoots f y = Finset.univ.image (fun i => b i y) :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hc, (hroots y hyband).1])).symm
  unfold g
  rw [hset, Finset.sum_image (by intro i hi j hj hij; exact hy hij)]

theorem density_analytic_of_roots (f : Flux) (hdeg : (P f).natDegree = f.q)
    (hroots : ∀ y ∈ band, (levelRoots f y).card = f.q ∧ ∀ e ∈ levelRoots f y,
      (P f).eval e = 4*y ∧ (P f).derivative.eval e ≠ 0) (x : ℝ) (hx : x ∈ band) : AnalyticAt ℝ (g f) x := by
  classical
  obtain ⟨b, hb0, hba, hbl, hg⟩ := density_local_branches f hdeg hroots x hx
  have hsum : AnalyticAt ℝ (fun y => ∑ i, rootWeight f (b i y)) x := by
    apply Finset.analyticAt_fun_sum
    intro i _
    have hreg := (hroots x hx).2 _ i.property |>.2
    have ha := rootWeight_analytic f i.val hreg
    rw [← hb0 i] at ha
    exact ha.comp (hba i)
  exact hsum.congr hg.symm
theorem second_deriv_sum {ι : Type*} [Fintype ι] (a : ι → ℝ → ℝ) (x : ℝ)
    (ha : ∀ i, AnalyticAt ℝ (a i) x) :
    deriv (deriv (fun y => ∑ i, a i y)) x = ∑ i, deriv (deriv (a i)) x := by
  classical
  have hder : deriv (fun y => ∑ i, a i y) =ᶠ[𝓝 x]
      (fun y => ∑ i, deriv (a i) y) := by
    filter_upwards [eventually_all.mpr (fun i => (ha i).eventually_analyticAt)] with y hy
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hy i).differentiableAt.hasDerivAt).deriv
  rw [hder.deriv_eq]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (ha i).deriv.differentiableAt.hasDerivAt).deriv

theorem density_convex_of_roots (f : Flux) (hdeg : (P f).natDegree = f.q)
    (hroots : ∀ y ∈ band, (levelRoots f y).card = f.q ∧ ∀ e ∈ levelRoots f y,
      (P f).eval e = 4*y ∧ (P f).derivative.eval e ≠ 0) :
    ConvexOn ℝ band (g f) := by
  classical
  have ha : ∀ x ∈ band, AnalyticAt ℝ (g f) x := density_analytic_of_roots f hdeg hroots
  refine convexOn_of_deriv2_nonneg' (convex_Ioo (-1:ℝ) 1)
    (fun x hx => (ha x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (ha x hx).deriv.differentiableAt.differentiableWithinAt) ?_
  intro x hx
  change 0 ≤ deriv (deriv (g f)) x
  obtain ⟨b, hb0, hba, hbl, hg⟩ := density_local_branches f hdeg hroots x hx
  have hwa : ∀ i, AnalyticAt ℝ (fun y => rootWeight f (b i y)) x := by
    intro i
    have hreg : (P f).derivative.eval (b i x) ≠ 0 := by
      rw [hb0 i]
      exact ((hroots x hx).2 _ i.property).2
    exact (rootWeight_analytic f (b i x) hreg).comp (hba i)
  rw [hg.deriv.deriv_eq, second_deriv_sum _ x hwa]
  apply Finset.sum_nonneg
  intro i _
  exact inverse_weight_convex_of_roots f hdeg
    (hroots 0 (by constructor <;> norm_num)) (b i) x (hba i) (hbl i)

end HarperSquare
