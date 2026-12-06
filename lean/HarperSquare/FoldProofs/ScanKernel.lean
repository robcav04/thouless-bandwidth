import HarperSquare.FoldProofs.ScanAverageSetup

noncomputable section
open scoped Topology ENNReal
open MeasureTheory Filter Set Matrix
namespace HarperSquare.FoldProofs

theorem ordered_entry_measurable {α : Type*} [MeasurableSpace α]
    (A : ℕ → α → Mat₂ ℂ) (hA : ∀ n i j, Measurable (fun x => A n x i j))
    (n : ℕ) (i j : Fin 2) : Measurable (fun x => ordered (fun m => A m x) n i j) := by
  induction n generalizing i j with
  | zero => simpa only [ordered] using (measurable_const : Measurable (fun _ : α => (1:Mat₂ ℂ) i j))
  | succ n ih =>
    simp only [ordered,Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ => (hA n i l).mul (ih l j)

theorem scanLevel_joint_measurable (f : Flux) :
    Measurable (fun p : ℝ×ℝ => scanLevel f p.1 p.2) := by
  have hr : ∀ n i j, Measurable (fun p : ℝ×ℝ =>
      Frow f (rapidity p.1) (phase p.2) (-1) n i j) := by
    intro n i j
    fin_cases i <;> fin_cases j <;> simp only [Frow,rowOver,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const]
    all_goals unfold rapidity phase; fun_prop
  have ho := ordered_entry_measurable (fun (n : ℕ) (p : ℝ×ℝ) => Frow f (rapidity p.1) (phase p.2) (-1) n) hr f.q
  have he : (fun p : ℝ×ℝ => D f (rapidity p.1) (phase p.2))=
      (fun p => ordered (fun n => Frow f (rapidity p.1) (phase p.2) (-1) n) f.q 0 0+
        ordered (fun n => Frow f (rapidity p.1) (phase p.2) (-1) n) f.q 1 1) := by
    funext p
    simp [D,transfer,Matrix.trace,Fin.sum_univ_two]
  have hD : Measurable (fun p : ℝ×ℝ => D f (rapidity p.1) (phase p.2)) := by
    rw [he]
    exact (ho 0 0).add (ho 1 1)
  exact (Complex.measurable_re.comp hD).div_const 4

theorem phaseScan_measurable (f : Flux) : Measurable (phaseScan f) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hm : Measurable (fun p : ℝ×ℝ => s.indicator (fun _ => (1:ℝ≥0∞)) (scanLevel f p.1 p.2)) :=
    (measurable_const.indicator hs).comp (scanLevel_joint_measurable f)
  have hi := hm.lintegral_prod_right' (ν := volume.restrict (Ioc (0:ℝ) (2*Real.pi)))
  have he : (fun k => phaseScan f k s)=(fun k => ENNReal.ofReal (f.q/(2*|Real.sin k|))*
      ∫⁻ θ in Ioc (0:ℝ) (2*Real.pi), s.indicator (fun _ => (1:ℝ≥0∞)) (scanLevel f k θ)) := by
    funext k
    have hF : Measurable (scanLevel f k) :=
      (continuous_iff_continuousAt.mpr fun θ => (scanLevel_analytic f k θ).continuousAt).measurable
    rw [phaseScan,Measure.smul_apply,smul_eq_mul,Measure.map_apply
      hF hs]
    congr 1
    rw [← lintegral_indicator_one (hF hs)]
    rfl
  rw [he]
  exact (by fun_prop : Measurable (fun k : ℝ => ENNReal.ofReal (f.q/(2*|Real.sin k|)))).mul hi

theorem phaseScan_level_null (f : Flux) (k s : ℝ) : phaseScan f k {s}=0 := by
  by_cases hk : Real.sin k=0
  · rw [phaseScan_at_stop f k hk]; simp
  · rw [phaseScan_coarea f k hk]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton s)

theorem averagedPhaseScan_level_null (f : Flux) (s : ℝ) : averagedPhaseScan f {s}=0 := by
  rw [averagedPhaseScan,Measure.bind_apply (measurableSet_singleton s) (phaseScan_measurable f).aemeasurable]
  simp only [phaseScan_level_null,lintegral_zero]

end HarperSquare.FoldProofs
