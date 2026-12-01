import HarperSquare.ProveCircuit.NodeRational
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Algebra.Polynomial

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
open Polynomial Set Filter
namespace HarperSquare.ProveCircuit
open RationalExpr

lemma inner_polynomial_expr (P : Polynomial ℂ) :
    ∃ e : RationalExpr, e.fieldValue = bivarCast (C P) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    obtain ⟨e,he⟩ := ihP
    obtain ⟨f,hf⟩ := ihQ
    exact ⟨.add e f, by simp only [fieldValue,he,hf,Polynomial.C_add,map_add]⟩
  | monomial n c =>
    refine ⟨.mul (.const c) (power .first n), ?_⟩
    simp only [fieldValue,fieldValue_power]
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.C_mul,Polynomial.C_pow,map_mul,map_pow]

lemma bivar_polynomial_expr (P : Bivar) :
    ∃ e : RationalExpr, e.fieldValue = bivarCast P := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    obtain ⟨e,he⟩ := ihP
    obtain ⟨f,hf⟩ := ihQ
    exact ⟨.add e f, by simp only [fieldValue,he,hf,map_add]⟩
  | monomial n c =>
    obtain ⟨e,he⟩ := inner_polynomial_expr c
    refine ⟨.mul e (power .second n), ?_⟩
    simp only [fieldValue,fieldValue_power,he]
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow]

lemma rational_pair_expr (r : RationalPair) :
    ∃ e : RationalExpr, e.fieldValue = r := by
  obtain ⟨N,D,hD,h⟩ := IsFractionRing.div_surjective (A := Bivar) r
  obtain ⟨e,he⟩ := bivar_polynomial_expr N
  obtain ⟨f,hf⟩ := bivar_polynomial_expr D
  refine ⟨.mul e (.inv f), ?_⟩
  simpa only [fieldValue,he,hf,div_eq_mul_inv] using h

lemma polynomial_nonzero_dense (P : Polynomial ℂ) (hP : P ≠ 0) :
    Dense {u : ℂ | P.eval u ≠ 0} := by
  have hfinite : Set.Finite {u : ℂ | P.IsRoot u} := Polynomial.finite_setOfPred_isRoot hP
  have hd := (dense_univ : Dense (univ : Set ℂ)).sdiff_finite hfinite
  have he : (univ \ {u : ℂ | P.IsRoot u}) = {u | P.eval u ≠ 0} := by
    ext u; simp [Polynomial.IsRoot]
  rwa [he] at hd

lemma bivar_analytic (P : Bivar) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun s => bivarEval s P) p := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    convert! ihP.add ihQ using 1
    funext s
    exact map_add (bivarEval s) P Q
  | monomial n c =>
    have hc : AnalyticAt ℂ (fun s : ℂ × ℂ => c.eval s.1) p :=
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) c) p.1 (mem_univ _)).comp analyticAt_fst
    convert! hc.mul (analyticAt_snd.pow n) using 1
    funext s
    simp only [bivarEval,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,
      Polynomial.coe_evalRingHom,Pi.mul_apply,Pi.pow_apply]

lemma bivar_continuous (P : Bivar) : Continuous (fun p : ℂ × ℂ => bivarEval p P) :=
  continuous_iff_continuousAt.mpr (fun p => (bivar_analytic P p).continuousAt)

/-- A nonzero bivariate polynomial cannot vanish on any open rectangle.
This is the proper-algebraic-exceptional-set step of Proposition 6.2. -/
lemma bivar_nonzero_dense (P : Bivar) (hP : P ≠ 0) :
    Dense {p : ℂ × ℂ | bivarEval p P ≠ 0} := by
  classical
  obtain ⟨n,hn⟩ : ∃ n, P.coeff n ≠ 0 := by
    by_contra h
    push_neg at h
    exact hP (by apply Polynomial.ext; intro n; simpa only [coeff_zero] using h n)
  apply dense_iff_inter_open.mpr
  intro O hO hne
  obtain ⟨p,hp⟩ := hne
  obtain ⟨U,V,hU,hV,hpU,hpV,hUV⟩ := isOpen_prod_iff.mp hO p.1 p.2 hp
  obtain ⟨u,huU,hu⟩ := (polynomial_nonzero_dense (P.coeff n) hn).inter_open_nonempty U hU ⟨p.1,hpU⟩
  have hpoly : P.map (Polynomial.evalRingHom u) ≠ 0 := by
    intro he
    have h := congrArg (fun Q : Polynomial ℂ => Q.coeff n) he
    simp only [Polynomial.coeff_map,Polynomial.coeff_zero,Polynomial.coe_evalRingHom] at h
    exact hu h
  obtain ⟨z,hzV,hz⟩ := (polynomial_nonzero_dense (P.map (Polynomial.evalRingHom u)) hpoly).inter_open_nonempty V hV ⟨p.2,hpV⟩
  refine ⟨(u,z),hUV ⟨huU,hzV⟩,?_⟩
  change (P.map (Polynomial.evalRingHom u)).eval z ≠ 0 at hz
  change bivarEval (u,z) P ≠ 0
  simpa only [bivarEval,Polynomial.coe_eval₂RingHom,Polynomial.eval_map] using hz

/-- The filter of complements of proper polynomial zero sets. Each of
its members contains a single open dense principal algebraic locus. -/
def rationalFilter : Filter (ℂ × ℂ) where
  sets := {S | ∃ D : Bivar, D ≠ 0 ∧ {p | bivarEval p D ≠ 0} ⊆ S}
  univ_sets := ⟨1,one_ne_zero,subset_univ _⟩
  sets_of_superset := by
    rintro S T ⟨D,hD,hDS⟩ hST
    exact ⟨D,hD,hDS.trans hST⟩
  inter_sets := by
    rintro S T ⟨D,hD,hDS⟩ ⟨E,hE,hET⟩
    refine ⟨D*E,mul_ne_zero hD hE,?_⟩
    intro p hp
    change bivarEval p (D*E) ≠ 0 at hp
    have h := mul_ne_zero_iff.mp (show bivarEval p D*bivarEval p E ≠ 0 by simpa only [map_mul] using hp)
    exact ⟨hDS h.1,hET h.2⟩

instance rationalFilter_neBot : NeBot rationalFilter := by
  constructor
  intro h
  have hempty : (∅ : Set (ℂ × ℂ)) ∈ rationalFilter := by rw [h]; trivial
  obtain ⟨D,hD,hDE⟩ := hempty
  obtain ⟨p,hp⟩ := (bivar_nonzero_dense D hD).nonempty
  exact hDE hp

lemma rationalFilter_open_dense {P : (ℂ × ℂ) → Prop} (h : ∀ᶠ p in rationalFilter, P p) :
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ Dense U ∧ ∀ p ∈ U, P p := by
  obtain ⟨D,hD,hDP⟩ := h
  exact ⟨{p | bivarEval p D ≠ 0}, isOpen_ne.preimage (bivar_continuous D),
    bivar_nonzero_dense D hD,hDP⟩

end HarperSquare.ProveCircuit


