import HarperSquare.FoldProofs.AnalyticFibres

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.FoldProofs

def intervalFibre (F : ℝ → ℝ) (a b s : ℝ) : Set ℝ := {E | E ∈ Icc a b ∧ F E=s}

def intervalDensity (F : ℝ → ℝ) (a b s : ℝ) : ℝ :=
  ∑' E : intervalFibre F a b s, |(deriv F E.val)⁻¹|

theorem compact_regular_branches (F : ℝ → ℝ) (hF : AnalyticOnNhd ℝ F univ)
    (hnot : ¬ ∃ c : ℝ, ∀ x, F x=c) (a b s : ℝ)
    (ha : F a ≠ s) (hb : F b ≠ s)
    (hr : ∀ E ∈ intervalFibre F a b s, deriv F E ≠ 0) :
    ∃ e : intervalFibre F a b s → ℝ → ℝ,
      (∀ i, e i s=i.val) ∧ (∀ i, AnalyticAt ℝ (e i) s) ∧
      ∀ᶠ y in 𝓝 s, (∀ i, e i y ∈ Ioo a b ∧ F (e i y)=y) ∧
        Function.Injective (fun i => e i y) ∧
        intervalFibre F a b y=Set.range (fun i => e i y) := by
  classical
  have hfinite : (intervalFibre F a b s).Finite := analytic_finite_fibre F hF hnot _ isCompact_Icc s
  letI := hfinite.fintype
  have hcharts (i : intervalFibre F a b s) : ∃ (e : ℝ → ℝ) (U : Set ℝ),
      e s=i.val ∧ AnalyticAt ℝ e s ∧ (F ∘ e) =ᶠ[𝓝 s] id ∧
      IsOpen U ∧ i.val ∈ U ∧ ∀ z ∈ U, e (F z)=z :=
    analytic_inverse_chart F hF s i.val i.property.2 (hr i.val i.property)
  choose e U he hea hel hUo hUi hUl using hcharts
  let W := ⋃ i, U i
  have hWo : IsOpen W := isOpen_iUnion hUo
  have hcompact : IsCompact (Icc a b \ W) := isCompact_Icc.diff hWo
  have hclosed : IsClosed (F '' (Icc a b \ W)) :=
    (hcompact.image (continuous_iff_continuousAt.mpr fun x => (hF x (mem_univ x)).continuousAt)).isClosed
  have hmiss : s ∉ F '' (Icc a b \ W) := by
    rintro ⟨E,⟨hE,hEW⟩,hEs⟩
    exact hEW (mem_iUnion.mpr ⟨⟨E,⟨hE,hEs⟩⟩,hUi ⟨E,⟨hE,hEs⟩⟩⟩)
  have hnear : ∀ᶠ y in 𝓝 s, y ∉ F '' (Icc a b \ W) := hclosed.isOpen_compl.mem_nhds hmiss
  have hint (i : intervalFibre F a b s) : i.val ∈ Ioo a b := by
    constructor
    · exact lt_of_le_of_ne i.property.1.1 (fun h => ha (h ▸ i.property.2))
    · exact lt_of_le_of_ne i.property.1.2 (fun h => hb (h ▸ i.property.2))
  have hei (i : intervalFibre F a b s) : ∀ᶠ y in 𝓝 s, e i y ∈ Ioo a b := by
    exact (hea i).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [he i]; exact hint i))
  have hsep (i j : intervalFibre F a b s) : ∀ᶠ y in 𝓝 s, e i y=e j y → i=j := by
    by_cases hij : i=j
    · exact Eventually.of_forall fun _ _ => hij
    have hne : e i s ≠ e j s := by rw [he i,he j]; exact fun h => hij (Subtype.ext h)
    exact (((hea i).continuousAt.ne_iff_eventually_ne (hea j).continuousAt).mp hne).mono
      fun _ hy h => False.elim (hy h)
  refine ⟨e,he,hea,?_⟩
  filter_upwards [hnear,eventually_all.mpr hel,eventually_all.mpr hei,
    eventually_all.mpr fun i => eventually_all.mpr (hsep i)] with y hy hlev hin hsep
  have hinj : Function.Injective (fun i => e i y) := fun i j hij => hsep i j hij
  refine ⟨fun i => ⟨hin i,hlev i⟩,hinj,?_⟩
  ext E
  constructor
  · intro hE
    have hEW : E ∈ W := by
      by_contra h
      exact hy ⟨E,⟨hE.1,h⟩,hE.2⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hEW
    exact ⟨i,by simpa only [hE.2] using hUl i E hi⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨(hin i).1.le,(hin i).2.le⟩,hlev i⟩

end HarperSquare.FoldProofs
