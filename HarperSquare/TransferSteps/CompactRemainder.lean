import HarperSquare.LayerProofs.FourierStop
import Mathlib.Analysis.Calculus.Taylor

/-! Proposition 4.3, last paragraph: the omitted Fourier coefficients give
an O(x³) remainder. Compact parameter integration supplies the required
finite differentiability directly from the analytic scan of Proposition 5.5.
No incident-coordinate, momentum-mean, or cut-residue theorem is needed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Set Filter
namespace HarperSquare.TransferSteps

theorem compact_integral_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ × ℝ → E}
    (hF : ∀ p, |p.2|<4 → AnalyticAt ℝ F p) (a b : ℝ) (hab : a≤b) (n : ℕ) :
    ContDiffOn ℝ n (fun t => ∫ k in a..b, F (k,t)) (Ioo (-2:ℝ) 2) := by
  have hd (m : ℕ) (t : ℝ) (ht : t∈Ioo (-2:ℝ) 2) :=
    LayerProofs.levelJet_integral_hasDerivAt hF m a b hab t (abs_lt.mpr ht)
  have hc : ∀ n m : ℕ, ContDiffOn ℝ n
      (fun t => ∫ k in a..b, LayerProofs.levelJet F m (k,t)) (Ioo (-2:ℝ) 2) := by
    intro n
    induction n with
    | zero =>
      intro m
      exact contDiffOn_zero.mpr (fun t ht => (hd m t ht).continuousAt.continuousWithinAt)
    | succ n ih =>
      intro m
      rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun t ht => (hd m t ht).differentiableAt.differentiableWithinAt,?_,?_⟩
      · simp
      · exact (ih (m+1)).congr (fun t ht => (hd m t ht).deriv)
  exact hc n 0

theorem layer_contDiff (f : Flux) (ell : ℤ) (n : ℕ) :
    ContDiffOn ℝ n (B f ell) (Ioo (-2:ℝ) 2) := by
  have hA (p : ℝ × ℝ) (hp : |p.2|<4) :
      AnalyticAt ℝ (fun kt : ℝ × ℝ => phase (-(ell:ℝ)*kt.1)*(R f kt.1 kt.2:ℂ)) p := by
    apply AnalyticAt.mul _ (LayerProofs.response_analytic f p hp)
    have hinner : AnalyticAt ℝ (fun kt : ℝ × ℝ => (-(ell:ℝ)*kt.1:ℝ)) p :=
      analyticAt_const.mul analyticAt_fst
    exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
      (((Complex.ofRealCLM.analyticAt _).comp hinner).mul analyticAt_const)
  exact contDiffOn_const.mul (compact_integral_contDiff hA 0 (2*Real.pi) (by positivity) n)

theorem smooth_taylor_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a b : ℝ) (ha : a<0) (hb : 0<b) (n : ℕ)
    (hf : ContDiffOn ℝ n f (Ioo a b)) :
    Asymptotics.IsBigO (𝓝 (0:ℝ))
      (fun x => f x-∑ i∈Finset.range n, x^i • taylor f i) (fun x : ℝ => x^n) := by
  have h0 : (0:ℝ)∈Ioo a b := ⟨ha,hb⟩
  have heval (x : ℝ) : taylorWithinEval f n (Ioo a b) 0 x =
      ∑ i∈Finset.range (n+1), x^i • taylor f i := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioo h0]
    simp only [sub_zero,taylor,smul_smul]
    congr 1
    ring
  have hh := (taylor_isLittleO (convex_Ioo a b) h0 hf).isBigO
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds h0)] at hh
  simp_rw [heval,sub_zero] at hh
  have hc : Asymptotics.IsBigO (𝓝 (0:ℝ))
      (fun x : ℝ => x^n • taylor f n) (fun x : ℝ => x^n) := by
    simpa only [smul_eq_mul,mul_one] using
      (Asymptotics.isBigO_refl (fun x : ℝ => x^n) (𝓝 0)).smul
        (Asymptotics.isBigO_const_const (taylor f n) (show (1:ℝ)≠0 by norm_num) (𝓝 (0:ℝ)))
  have hsum := hh.add hc
  convert hsum using 1
  funext x
  rw [Finset.sum_range_succ]
  abel

end HarperSquare.TransferSteps
