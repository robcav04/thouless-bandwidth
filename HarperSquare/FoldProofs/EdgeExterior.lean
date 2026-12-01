import HarperSquare.EnergyHyperbolic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
open scoped Topology
open MeasureTheory Filter Set Polynomial
namespace HarperSquare.FoldProofs

theorem inward_critical_neighbourhood (p : ℝ[X]) (s e : ℝ) (hs : s=1 ∨ s=-1)
    (he : p.eval e=4*s) (hd : p.derivative.eval e=0)
    (hc : s*p.derivative.derivative.eval e<0) :
    ∃ U : Set ℝ, IsOpen U ∧ e ∈ U ∧ ∀ E ∈ U, s*p.eval E ≤ 4 := by
  have hs2 : s^2=1 := by rcases hs with rfl | rfl <;> norm_num
  have hfirst : deriv (fun E => s*p.eval E) = (fun E => s*p.derivative.eval E) := by
    funext E
    exact ((p.hasDerivAt E).const_mul s).deriv
  have hsecond : deriv (deriv (fun E => s*p.eval E)) e = s*p.derivative.derivative.eval e := by
    rw [hfirst]
    exact ((p.derivative.hasDerivAt e).const_mul s).deriv
  have hmax : IsLocalMax (fun E => s*p.eval E) e :=
    isLocalMax_of_deriv_deriv_neg (by rw [hsecond]; exact hc)
      (by rw [hfirst]; simp [hd]) (p.continuous.const_mul s).continuousAt
  obtain ⟨U, hU, hUo, heU⟩ := eventually_nhds_iff.mp hmax
  refine ⟨U, hUo, heU, ?_⟩
  intro E hE
  have hh := hU E hE
  change s*p.eval E ≤ s*p.eval e at hh
  rw [he] at hh
  nlinarith

theorem finite_nonzero_lower (S : Finset ℝ) (v : ℝ → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ e ∈ S, v e ≠ 0 → c < |v e| := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert e S he ih =>
    obtain ⟨c, hc, hS⟩ := ih
    by_cases hv : v e=0
    · refine ⟨c, hc, ?_⟩
      intro x hx hxv
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact False.elim (hxv hv)
      · exact hS x hx hxv
    · refine ⟨min c (|v e|/2), lt_min hc (by positivity), ?_⟩
      intro x hx hxv
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (min_le_right _ _).trans_lt (by linarith [abs_pos.mpr hv])
      · exact (min_le_left _ _).trans_lt (hS x hx hxv)

/-- Stationary edge roots have no exterior continuation; all nearby exterior
roots therefore have a derivative uniformly separated from zero. -/
theorem exterior_edge_derivative_bound (p : ℝ[X]) (hp : 0 < p.natDegree)
    (s : ℝ) (hs : s=1 ∨ s=-1)
    (hcur : ∀ e, p.eval e=4*s → p.derivative.eval e=0 →
      s*p.derivative.derivative.eval e<0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 s, 1 < s*y →
      ∀ e : ℝ, p.eval e=4*y → c < |p.derivative.eval e| := by
  classical
  let S := (p-C (4*s)).roots.toFinset
  have hne : p-C (4*s) ≠ 0 := by
    intro hh
    have hd := congrArg Polynomial.natDegree (sub_eq_zero.mp hh)
    rw [natDegree_C] at hd
    omega
  have hmem (e : ℝ) : e ∈ S ↔ p.eval e=4*s := by
    simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
      eval_sub, eval_C, sub_eq_zero]
  obtain ⟨c, hc, hlow⟩ := finite_nonzero_lower S p.derivative.eval
  let Cset : Set ℝ := {e | p.eval e=4*s ∧ p.derivative.eval e=0}
  have hnb (e : Cset) : ∃ U : Set ℝ, IsOpen U ∧ e.val ∈ U ∧ ∀ E ∈ U, s*p.eval E ≤ 4 :=
    inward_critical_neighbourhood p s e.val hs e.property.1 e.property.2
      (hcur _ e.property.1 e.property.2)
  choose U hUo heU hUbound using hnb
  let W : Set ℝ := {E | c < |p.derivative.eval E|} ∪ ⋃ e : Cset, U e
  have hWo : IsOpen W := (isOpen_lt continuous_const p.derivative.continuous.abs).union
    (isOpen_iUnion hUo)
  have hcover (e : ℝ) (he : p.eval e=4*s) : e ∈ W := by
    by_cases hd : p.derivative.eval e=0
    · exact Or.inr (mem_iUnion.mpr ⟨⟨e, he, hd⟩, heU ⟨e, he, hd⟩⟩)
    · exact Or.inl (hlow e ((hmem e).mpr he) hd)
  have hex : 4*s ∉ p.eval '' Wᶜ := by
    rintro ⟨e, heW, he⟩
    exact heW (hcover e he)
  have hnear : ∀ᶠ y in 𝓝 s, 4*y ∉ p.eval '' Wᶜ :=
    (p.isClosedMap_eval Wᶜ hWo.isClosed_compl).isOpen_compl.mem_nhds hex |>
      (continuous_const.mul continuous_id).continuousAt.tendsto.eventually
  refine ⟨c, hc, hnear.mono ?_⟩
  intro y hy hsy e he
  have heW : e ∈ W := by
    by_contra hh
    exact hy ⟨e, hh, he⟩
  rcases heW with hgood | hbad
  · exact hgood
  · obtain ⟨r, hr⟩ := mem_iUnion.mp hbad
    have hb := hUbound r e hr
    rw [he] at hb
    nlinarith

end HarperSquare.FoldProofs
