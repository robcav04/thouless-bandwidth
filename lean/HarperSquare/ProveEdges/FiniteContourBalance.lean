import HarperSquare.ProveEdges.UpperPieces
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open scoped Topology
open MeasureTheory Filter Set
namespace HarperSquare.ProveEdges

/-- The real part of the finite indented contour telescopes. Inductively
remove its last small semicircle; its diameter integral tends to zero.
This is the finite-contour bookkeeping in 9.2, Steps 1–3. -/
lemma finite_indented_real_balance (s : Finset ℝ) (G J L : ℝ → ℝ)
    (hG : ∀ a b : ℝ, IntervalIntegrable G volume a b)
    (hjumps : ∀ c ∈ s, Tendsto (fun r : ℝ => J (c-r)-J (c+r)) (𝓝[>] 0) (𝓝 (L c))) :
    ∀ a b : ℝ, a < b → (∀ c ∈ s, a < c ∧ c < b) →
      (∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
        (∀ c ∈ s, c ∉ Icc u v) → (∫ t in u..v, G t) = J u-J v) →
      (∫ t in a..b, G t) = J a-J b-∑ c ∈ s, L c := by
  classical
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 (0:ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  induction s using Finset.induction_on_max with
  | empty =>
    intro a b hab hs hline
    simpa using hline a b le_rfl hab.le le_rfl (by simp)
  | insert c s hmax ih =>
    intro a b hab hs hline
    have hcs : c ∉ s := by intro hc; exact (lt_irrefl c) (hmax c hc)
    have hc := hs c (Finset.mem_insert_self c s)
    have hprev : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ e ∈ s, e < c-r := by
      rw [eventually_all_finset]
      intro e he
      have ht : Tendsto (fun r : ℝ => c-r) (𝓝[>] 0) (𝓝 c) := by
        simpa using tendsto_const_nhds.sub hid
      exact ht.eventually_const_lt (hmax e he)
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
        (∫ t in a..b, G t) = J a-J b-(∑ e ∈ s, L e)-
          (J (c-r)-J (c+r))+(∫ t in (c-r)..(c+r), G t) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hc.1),
        Ioo_mem_nhdsGT (sub_pos.mpr hc.2), hprev] with r hra hrb hpr
      have hau : a < c-r := by linarith [hra.2]
      have hvb : c+r < b := by linarith [hrb.2]
      have hleft := ih (fun e he => hjumps e (Finset.mem_insert_of_mem he))
        a (c-r) hau (fun e he => ⟨(hs e (Finset.mem_insert_of_mem he)).1, hpr e he⟩)
        (by
          intro u v hau huv hvu hav
          apply hline u v hau huv (hvu.trans (by linarith [hc.2, hra.1]))
          intro e he hev
          rcases Finset.mem_insert.mp he with rfl | he
          · linarith [hev.2, hra.1]
          · exact hav e he hev)
      have hright := hline (c+r) b (by linarith [hc.1, hra.1]) hvb.le le_rfl (by
        intro e he hev
        rcases Finset.mem_insert.mp he with rfl | he
        · linarith [hev.1, hra.1]
        · have hh := hmax e he; linarith [hev.1, hra.1])
      have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals (hG a (c-r)) (hG (c-r) (c+r))
      have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals (hG a (c+r)) (hG (c+r) b)
      rw [← hsplit₂, ← hsplit₁, hleft, hright]
      ring
    have hhole : Tendsto (fun r : ℝ => ∫ t in (c-r)..(c+r), G t)
        (𝓝[>] 0) (𝓝 0) := by
      have hcp : Tendsto (fun r : ℝ => c+r) (𝓝[>] 0) (𝓝 c) := by simpa using hid.const_add c
      have hcm : Tendsto (fun r : ℝ => c-r) (𝓝[>] 0) (𝓝 c) := by simpa using hid.const_sub c
      have hh := ((intervalIntegral.continuous_primitive hG c).continuousAt.tendsto.comp hcp).sub
        ((intervalIntegral.continuous_primitive hG c).continuousAt.tendsto.comp hcm)
      simp only [Function.comp_def, intervalIntegral.integral_same, sub_self] at hh
      apply hh.congr'
      filter_upwards [] with r
      exact intervalIntegral.integral_interval_sub_left (hG c (c+r)) (hG c (c-r))
    have hlim := ((hjumps c (Finset.mem_insert_self c s)).const_sub
      (J a-J b-(∑ e ∈ s, L e))).add hhole
    have hconst : Tendsto (fun _r : ℝ => ∫ t in a..b, G t) (𝓝[>] 0)
        (𝓝 (J a-J b-(∑ e ∈ s, L e)-L c)) := by
      simpa only [add_zero] using hlim.congr' (hev.mono (fun _ h => h.symm))
    have heq := tendsto_nhds_unique tendsto_const_nhds hconst
    rw [Finset.sum_insert hcs]
    linarith

end HarperSquare.ProveEdges
