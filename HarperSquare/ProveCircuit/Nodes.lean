import HarperSquare.PreprintAxial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
open scoped Topology
open Set Filter Matrix Polynomial
namespace HarperSquare.ProveCircuit
open HarperSquare.Preprint

/-- Proposition 6.2, square-root choices: a nonzero analytic function
has a local analytic square root. Normalising its value to 1 chooses a
slit-plane branch without imposing a global branch cut on the chart. -/
lemma analytic_square_root (g : Pair → ℂ) (p : Pair)
    (hg : AnalyticAt ℂ g p) (h0 : g p ≠ 0) :
    ∃ a : Pair → ℂ, AnalyticAt ℂ a p ∧ a p ≠ 0 ∧ ∀ s, (a s)^2 = g s := by
  let r : ℂ := (g p) ^ ((2:ℂ)⁻¹)
  have hr : r^2 = g p := Complex.cpow_nat_inv_pow _ (by decide : (2:ℕ) ≠ 0)
  let a : Pair → ℂ := fun s => r*((g s/g p)^((2:ℂ)⁻¹))
  have ha : AnalyticAt ℂ a p := by
    apply analyticAt_const.mul
    apply (hg.div analyticAt_const h0).cpow analyticAt_const
    change g p/g p ∈ Complex.slitPlane
    simpa only [div_self h0] using Complex.one_mem_slitPlane
  have hasq (s : Pair) : (a s)^2 = g s := by
    dsimp [a]
    have hsq : ((g s/g p)^((2:ℂ)⁻¹))^2 = g s/g p :=
      Complex.cpow_nat_inv_pow _ (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow, hr, hsq]
    field_simp
  refine ⟨a,ha,?_,hasq⟩
  intro hz
  exact h0 (by simpa [hz] using (hasq p).symm)

/-- The last step of Proposition 6.2: from analytic nonzero node power
and gain choose (a,b) with ab=η^q and b/a=Λ. Negating both gives the
other square-root choice. -/
lemma analytic_wrap_choices (q : ℕ) (η Λ : Pair → ℂ) (p : Pair)
    (hη : AnalyticAt ℂ η p) (hΛ : AnalyticAt ℂ Λ p)
    (hη0 : η p ≠ 0) (hΛ0 : Λ p ≠ 0) :
    ∃ a b : Pair → ℂ, AnalyticAt ℂ a p ∧ AnalyticAt ℂ b p ∧
      a p ≠ 0 ∧ b p ≠ 0 ∧
      (∀ᶠ s in 𝓝 p, a s*b s = (η s)^q ∧ b s/a s = Λ s) := by
  obtain ⟨a,ha,ha0,hasq⟩ := analytic_square_root (fun s => (η s)^q/Λ s) p
    ((hη.pow q).div hΛ hΛ0) (div_ne_zero (pow_ne_zero q hη0) hΛ0)
  refine ⟨a, (fun s => a s*Λ s), ha, ha.mul hΛ, ha0, mul_ne_zero ha0 hΛ0, ?_⟩
  filter_upwards [ha.continuousAt.eventually_ne ha0,
    hΛ.continuousAt.eventually_ne hΛ0] with s hsa hsΛ
  constructor
  · calc
      a s * (a s * Λ s) = (a s)^2 * Λ s := by ring
      _ = (η s)^q := by rw [hasq]; field_simp
  · field_simp

/-- The axial updates in (6.1) are rational functions of nonzero
(u,z,η); substituting an analytic node therefore gives analytic gain. -/
lemma node_gain_analytic (f : Flux) (η : Pair → ℂ) (p : Pair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) (hη : AnalyticAt ℂ η p) (hη0 : η p ≠ 0) :
    AnalyticAt ℂ (fun s : Pair => axialGain f s.1 s.2 (η s)) p := by
  have hu : AnalyticAt ℂ (fun s : Pair => s.1) p := analyticAt_fst
  have hz : AnalyticAt ℂ (fun s : Pair => s.2) p := analyticAt_snd
  have ha := hu.mul hz
  have hb := hz.div hu hp.1
  have ha0 : p.1*p.2 ≠ 0 := mul_ne_zero hp.1 hp.2
  have hb0 : p.2/p.1 ≠ 0 := div_ne_zero hp.2 hp.1
  have hω : omega f ≠ 0 := Complex.exp_ne_zero _
  have hstep (n : ℕ) (i j : Fin 2) :
      AnalyticAt ℂ (fun s : Pair => axialStep (s.1*s.2) (s.2/s.1) (omega f^n*η s) i j) p := by
    have he : AnalyticAt ℂ (fun s : Pair => omega f^n*η s) p := analyticAt_const.mul hη
    have he0 : omega f^n*η p ≠ 0 := mul_ne_zero (pow_ne_zero n hω) hη0
    have hfirst (i j : Fin 2) : AnalyticAt ℂ
        (fun s : Pair => axialFirst (s.1*s.2) (s.2/s.1) (omega f^n*η s) i j) p := by
      fin_cases i <;> fin_cases j <;> dsimp [axialFirst]
      · exact analyticAt_const
      · exact analyticAt_const
      · exact ha.sub (he.inv he0)
      · exact hb
    have hsecond (i j : Fin 2) : AnalyticAt ℂ
        (fun s : Pair => axialSecond (s.1*s.2) (s.2/s.1) (omega f^n*η s) i j) p := by
      fin_cases i <;> fin_cases j <;> dsimp [axialSecond]
      · exact hb.inv hb0
      · exact analyticAt_const.sub (he.div ha ha0)
      · exact analyticAt_const
      · exact analyticAt_const
    simp only [axialStep, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hsecond i 0).mul (hfirst 0 j)).add ((hsecond i 1).mul (hfirst 1 j))
  have hord (n : ℕ) (i j : Fin 2) : AnalyticAt ℂ
      (fun s : Pair => ordered (fun k => axialStep (s.1*s.2) (s.2/s.1) (omega f^k*η s)) n i j) p := by
    induction n generalizing i j with
    | zero => exact analyticAt_const
    | succ n ih =>
      simp only [ordered, Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hstep n i 0).mul (ih 0 j)).add ((hstep n i 1).mul (ih 1 j))
  exact hord f.q 1 1

/-- The cleared node polynomial and the determinant-one free-wrap
identity of Proposition 6.1 show that every charted node has nonzero gain. -/
lemma charted_node_gain_ne_zero (f : Flux) (p : Pair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*f.q-1) → Pair → ℂ) (hη : NodeCharts f p η)
    (j : Fin (2*f.q-1)) : axialGain f p.1 p.2 (η j p) ≠ 0 := by
  have hη0 := (hη.1 j).2
  have hsplit := hη.2.self_of_nhds
  have hroot : (nodePolynomial f p.1 p.2).eval (η j p) = 0 := by
    rw [hsplit, Polynomial.eval_mul]
    have hv : (∏ k : Fin (2*f.q-1), (X-C (η k p))).eval (η j p) = 0 := by
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp
    rw [hv, mul_zero]
  have hω : omega f ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨cm,cp,c0,hcm,hcp,hc0,hform⟩ := axial_degrees (fun n => omega f^n) f.q
    (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt f.q_pos))
    (fun n _ => pow_ne_zero n hω) (by simp)
  have ha0 := mul_ne_zero hp.1 hp.2
  have hb0 := div_ne_zero hp.2 hp.1
  obtain ⟨hdegm,hdegp,hlm,hlp,h0p,h0m,hformula⟩ := hform (p.1*p.2) (p.2/p.1) ha0 hb0
  have he := (hformula (η j p) hη0).1
  change (nodePolynomial f p.1 p.2).eval (η j p) =
    (p.1*p.2)*(η j p)^(f.q-1)/(p.2/p.1)*(axialTransfer f p.1 p.2 (η j p)) 0 1 at he
  rw [hroot] at he
  have hcoef : (p.1*p.2)*(η j p)^(f.q-1)/(p.2/p.1) ≠ 0 :=
    div_ne_zero (mul_ne_zero ha0 (pow_ne_zero _ hη0)) hb0
  have hnode : backwardNode f p.1 p.2 (η j p) :=
    ⟨hη0, (mul_eq_zero.mp he.symm).resolve_left hcoef⟩
  exact (free_wraps f p.1 p.2 (η j p) hp.1 hp.2 hnode).1

/-- Proposition 6.2, the full square-root-choice clause once analytic
node charts, with their multiplicities, have been constructed. -/
lemma node_wrap_charts (f : Flux) (p : Pair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*f.q-1) → Pair → ℂ) (hη : NodeCharts f p η) :
    ∃ a b : Fin (2*f.q-1) → Pair → ℂ,
      ∀ j, AnalyticAt ℂ (a j) p ∧ AnalyticAt ℂ (b j) p ∧
        a j p ≠ 0 ∧ b j p ≠ 0 ∧
        (∀ᶠ s in 𝓝 p, a j s*b j s = (η j s)^f.q ∧
          b j s/a j s = axialGain f s.1 s.2 (η j s)) := by
  classical
  have hex (j : Fin (2*f.q-1)) := analytic_wrap_choices f.q (η j)
    (fun s : Pair => axialGain f s.1 s.2 (η j s)) p (hη.1 j).1
    (node_gain_analytic f (η j) p hp (hη.1 j).1 (hη.1 j).2) (hη.1 j).2
    (charted_node_gain_ne_zero f p hp η hη j)
  choose a b hab using hex
  exact ⟨a,b,hab⟩

/-- Proposition 6.2, n=1 in the printed degree induction: the single
node is η=uz, its surviving gain is z/u, and its two free-wrap choices
are ±(u,z). This is a local chart on the entire complex torus. -/
lemma one_site_node_charts (f : Flux) (hq : f.q = 1) (p : Pair)
    (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ∃ η : Fin (2*f.q-1) → Pair → ℂ, NodeCharts f p η ∧
      ∃ a b : Fin (2*f.q-1) → Pair → ℂ,
        ∀ j, AnalyticAt ℂ (a j) p ∧ AnalyticAt ℂ (b j) p ∧
          a j p ≠ 0 ∧ b j p ≠ 0 ∧
          (∀ᶠ s in 𝓝 p, a j s*b j s = (η j s)^f.q ∧
            b j s/a j s = axialGain f s.1 s.2 (η j s)) := by
  let η : Fin (2*f.q-1) → Pair → ℂ := fun _ a => a.1*a.2
  refine ⟨η, ⟨?_, ?_⟩, (fun _ a => a.1), (fun _ a => a.2), ?_⟩
  · intro j
    exact ⟨analyticAt_fst.mul analyticAt_snd, mul_ne_zero hp.1 hp.2⟩
  · apply Eventually.of_forall
    intro a
    simp only [nodePolynomial, hq, clearedAxial]
    have hl : (C (a.1*a.2)-X : Polynomial ℂ).leadingCoeff = -1 := by
      rw [show C (a.1*a.2)-X = -(X-C (a.1*a.2)) by ring,
        Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X_sub_C]
    simp only [hl, η, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hq]
    norm_num
  · intro j
    refine ⟨analyticAt_fst, analyticAt_snd, hp.1, hp.2, ?_⟩
    apply Eventually.of_forall
    intro a
    constructor
    · simp [η, hq]
    · simp [axialGain, axialTransfer, axialProduct, hq, ordered,
        axialStep, axialSecond, axialFirst, Matrix.mul_apply, Fin.sum_univ_two]

end HarperSquare.ProveCircuit





