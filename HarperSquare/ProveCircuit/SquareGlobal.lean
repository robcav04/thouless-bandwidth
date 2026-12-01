import HarperSquare.ProveCircuit.SquareProjection
import HarperSquare.ProveCircuit.SquareGlue
import HarperSquare.ProveCircuit.SquareLocal

set_option autoImplicit false
noncomputable section
open scoped Topology
open Set Filter Topology
namespace HarperSquare.ProveCircuit
open HarperSquare.Preprint

/-- The reciprocal graph has a closed polynomial description, including
its nonzero-coordinate condition uv=1. -/
lemma transition_polynomial (x : ℝ) (a b : ChartPoints x) :
    Transition x a b ↔ a.1 ≠ b.1 ∧ a.2.val.1*b.2.val.1 = 1 ∧
      a.2.val.2 = b.2.val.2*a.2.val.1^2 := by
  constructor
  · rintro ⟨hs,hu,hbu,hbR⟩
    refine ⟨hs, ?_, ?_⟩
    · rw [hbu, mul_inv_cancel₀ hu]
    · rw [hbR]; field_simp [hu]
  · rintro ⟨hs,hmul,hR⟩
    have hu : a.2.val.1 ≠ 0 := by intro h; simp [h] at hmul
    refine ⟨hs,hu,?_,?_⟩
    · rw [← one_div a.2.val.1]
      apply (eq_div_iff hu).mpr
      simpa only [mul_comm] using hmul
    · exact (eq_div_iff (pow_ne_zero 2 hu)).mpr hR.symm

lemma curve_hausdorff (x : ℝ) : T2Space (Curve x) := by
  let π : ChartPoints x → Curve x := quotientMap x
  have hπ : IsOpenQuotientMap π :=
    IsOpenQuotientMap.of_isOpenMap_isQuotientMap (curve_quotient_open x) (quotient_isQuotient x)
  apply (t2Space_iff_of_isOpenQuotientMap hπ).mpr
  have hside : IsClosed {p : ChartPoints x × ChartPoints x | p.1.1 ≠ p.2.1} :=
    (isClosed_discrete {a : Bool × Bool | a.1 ≠ a.2}).preimage
      (continuous_fst.fst.prodMk continuous_snd.fst)
  have h1 : IsClosed {p : ChartPoints x × ChartPoints x |
      p.1.2.val.1*p.2.2.val.1 = (1:ℂ)} := by
    apply isClosed_eq <;> fun_prop
  have h2 : IsClosed {p : ChartPoints x × ChartPoints x |
      p.1.2.val.2 = p.2.2.val.2*p.1.2.val.1^2} := by
    apply isClosed_eq <;> fun_prop
  have ht : IsClosed {p : ChartPoints x × ChartPoints x | Transition x p.1 p.2} := by
    simpa only [transition_polynomial, setOf_and] using hside.inter (h1.inter h2)
  have he : {p : ChartPoints x × ChartPoints x | π p.1 = π p.2} =
      {p | p.1 = p.2} ∪ {p | Transition x p.1 p.2} := by
    ext p
    exact curve_eq_iff x p.1 p.2
  rw [he]
  exact (isClosed_eq continuous_fst continuous_snd).union ht

/-- Lemma 6.4(ii), compactifying over the u-sphere: the two compact
regions |u|≤1 cover after the reciprocal identification. -/
lemma curve_compact (x : ℝ) : CompactSpace (Curve x) := by
  let K : Set (Patch x) := projection x ⁻¹' Metric.closedBall 0 1
  have hK : IsCompact K := (projection_proper x).isCompact_preimage (isCompact_closedBall _ _)
  let C : Set (ChartPoints x) := univ ×ˢ K
  have hC : IsCompact C := isCompact_univ.prod hK
  let π : ChartPoints x → Curve x := quotientMap x
  have hc : Continuous π := quotient_continuous x
  have himage : π '' C = univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨a,rfl⟩ := Quotient.exists_rep z
    by_cases hn : ‖a.2.val.1‖ ≤ 1
    · exact ⟨a,⟨mem_univ _, by simpa only [K,projection,mem_preimage,
        Metric.mem_closedBall,dist_zero_right] using hn⟩,rfl⟩
    · have hu : a.2.val.1 ≠ 0 := by intro h; simp [h] at hn
      let b : ChartPoints x := (reciprocal x ⟨a,hu⟩).val
      have hb : b ∈ C := by
        refine ⟨mem_univ _, ?_⟩
        change dist (a.2.val.1⁻¹) 0 ≤ 1
        rw [dist_zero_right, norm_inv]
        exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge hn))
      have he : π a = π b := (curve_eq_iff x a b).mpr
        (Or.inr ((transition_reciprocal x a b).mpr ⟨hu,rfl⟩))
      exact ⟨b,hb,he.symm⟩
  constructor
  simpa only [himage] using hC.image hc

/-- Lemma 6.4(ii): both affine sheet charts are connected and overlap,
so their two images form one connected compact curve. -/
lemma curve_preconnected (x : ℝ) : PreconnectedSpace (Curve x) := by
  letI : PreconnectedSpace (Patch x) := patch_preconnected x
  have ht : Continuous (patchMap x true) := (patch_openEmbedding x true).continuous
  have hf : Continuous (patchMap x false) := (patch_openEmbedding x false).continuous
  let p : Patch x := ⟨(1,Complex.sqrt (quartic x 1)),square_root_sq _⟩
  have he : patchMap x true p = patchMap x false p := by
    apply (curve_eq_iff x (true,p) (false,p)).mpr
    right
    refine ⟨by change (true:Bool) ≠ false; decide, by norm_num, by simp [p], by simp [p]⟩
  have hboth : (range (patchMap x true) ∩ range (patchMap x false)).Nonempty :=
    ⟨patchMap x true p, ⟨p,rfl⟩, ⟨p,he.symm⟩⟩
  have hconn := IsPreconnected.union' hboth (isPreconnected_range ht) (isPreconnected_range hf)
  have hcover : range (patchMap x true) ∪ range (patchMap x false) = univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨⟨side,p⟩,rfl⟩ := Quotient.exists_rep z
    cases side
    · exact Or.inr ⟨p,rfl⟩
    · exact Or.inl ⟨p,rfl⟩
  exact ⟨by simpa only [hcover] using hconn⟩

/-- All clauses of the public compactification theorem, for the same
concrete quotient (the public definitions unfold to these objects). -/
theorem square_compactification (x : ℝ) (hx : 0 < |x| ∧ |x| < 1) :
    CompactSpace (Curve x) ∧ T2Space (Curve x) ∧ PreconnectedSpace (Curve x) ∧
    (∀ side, IsOpenEmbedding (patchMap x side)) ∧
    (∀ side (p : Patch x), velocity x side p.val ≠ 0 ∧ RegularTime x side p) ∧
    (∀ p : Curve x, ∃ side a, patchMap x side a = p) := by
  exact ⟨curve_compact x, curve_hausdorff x, curve_preconnected x,
    patch_openEmbedding x, (fun side p => ⟨square_velocity_ne_zero x hx side p,
      square_regular_time x hx side p⟩), square_patches_cover x⟩

end HarperSquare.ProveCircuit



