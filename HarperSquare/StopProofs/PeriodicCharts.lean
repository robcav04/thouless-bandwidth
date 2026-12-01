import HarperSquare.StopProofs.BranchCharts
import Mathlib.Algebra.Ring.Periodic

noncomputable section
open scoped Topology Matrix.Norms.Elementwise
open Filter Set Matrix
namespace HarperSquare.StopProofs

lemma pulse_add_turn (f : Flux) (A : Block f) (k : ℝ) :
    pulse f A (k+2*Real.pi)= -pulse f A k := by
  rw [pulse,show (k+2*Real.pi)/2=k/2+Real.pi by ring,
    Real.cos_add_pi,Real.sin_add_pi,pulse]
  simp [neg_smul,neg_mul,add_comm]

lemma tick_add_turn (f : Flux) (a b k : ℝ) : tick f a b (k+2*Real.pi)=tick f a b k := by
  simp only [tick,pulse_add_turn,Matrix.neg_mul,Matrix.mul_neg,neg_neg]

lemma tiedTick_add_turn (f : Flux) (k t : ℝ) : tiedTick f (k+2*Real.pi) t=tiedTick f k t :=
  tick_add_turn f _ _ _

lemma rapidity_add_turn (k : ℝ) : rapidity (k+2*Real.pi)=rapidity k := by
  rw [rapidity,show (k+2*Real.pi)/2=k/2+Real.pi by ring,Real.cos_add_pi,Real.sin_add_pi]
  simp [rapidity]

lemma elapsed_add_turn (f : Flux) (k t : ℝ) (z : ℂ) :
    elapsedSlope f (k+2*Real.pi) z=elapsedSlope f k z := by
  simp only [elapsedSlope,phaseSlope,Real.sin_add_two_pi,rapidity_add_turn]

lemma tiedTick_sub_turns (f : Flux) (k t : ℝ) (n : ℤ) :
    tiedTick f (k-(n:ℝ)*(2*Real.pi)) t=tiedTick f k t :=
  (show Function.Periodic (fun k => tiedTick f k t) (2*Real.pi) from
    fun k => tiedTick_add_turn f k t).sub_int_mul_eq n

lemma elapsed_sub_turns (f : Flux) (k : ℝ) (z : ℂ) (n : ℤ) :
    elapsedSlope f (k-(n:ℝ)*(2*Real.pi)) z=elapsedSlope f k z :=
  (show Function.Periodic (fun k => elapsedSlope f k z) (2*Real.pi) from
    fun k => elapsed_add_turn f k 0 z).sub_int_mul_eq n

lemma sin_sub_turns (k : ℝ) (n : ℤ) : Real.sin (k-(n:ℝ)*(2*Real.pi))=Real.sin k :=
  (show Function.Periodic Real.sin (2*Real.pi) from Real.sin_add_two_pi).sub_int_mul_eq n

lemma tickRoots_sub_turns (f : Flux) (k t : ℝ) (n : ℤ) :
    tickRoots f (k-(n:ℝ)*(2*Real.pi)) t=tickRoots f k t := by
  simp only [tickRoots,tiedTick_sub_turns]

def LocalClockChart.translate {f : Flux} {a t : ℝ} {z₀ : ℂ} {v₀ : ℝ}
    (L : LocalClockChart f a t z₀ v₀) (n : ℤ) :
    LocalClockChart f (a+(n:ℝ)*(2*Real.pi)) t z₀ v₀ := by
  let c : ℝ := (n:ℝ)*(2*Real.pi)
  let m : ℝ × ℝ → ℝ × ℝ := fun kt => (kt.1-c,kt.2)
  have hm : AnalyticAt ℝ m (a+c,t) := (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
  have hm0 : m (a+c,t)=(a,t) := by simp [m]
  have hz := L.analytic_z.comp_of_eq hm hm0
  have hv := L.analytic_speed.comp_of_eq hm hm0
  have ht : Tendsto m (𝓝 (a+c,t)) (𝓝 (a,t)) := by simpa only [hm0] using hm.continuousAt.tendsto
  refine ⟨(fun kt => L.z (m kt)),(fun kt => L.speed (m kt)),hz,hv,?_,?_,?_,?_⟩
  · change L.z (m (a+c,t))=z₀
    rw [hm0,L.initial_z]
  · change L.speed (m (a+c,t))=v₀
    rw [hm0,L.initial_speed]
  · filter_upwards [ht.eventually L.root] with kt hr
    change (tiedTick f kt.1 kt.2).charpoly.eval (L.z (kt.1-c,kt.2))=0
    rw [← tiedTick_sub_turns f kt.1 kt.2 n]
    exact hr
  · filter_upwards [ht.eventually L.running] with kt hr hk
    have hs : Real.sin (kt.1-c)≠0 := by simpa only [c,sin_sub_turns] using hk
    change L.speed (kt.1-c,kt.2)=elapsedSlope f kt.1 (L.z (kt.1-c,kt.2))
    rw [hr hs,elapsed_sub_turns]

def CompleteClockCharts.translate {f : Flux} {a t : ℝ} (A : CompleteClockCharts f a t) (n : ℤ) :
    CompleteClockCharts f (a+(n:ℝ)*(2*Real.pi)) t := by
  let c : ℝ := (n:ℝ)*(2*Real.pi)
  have hm : Tendsto (fun k : ℝ => k-c) (𝓝[≠] (a+c)) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : ContinuousAt (fun k : ℝ => k-c) (a+c) := continuousAt_id.sub_const c
      simpa only [add_sub_cancel_right] using hc.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {a+c}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with k hk
      change k-c≠a
      have hn : k≠a+c := by simpa using hk
      intro h
      apply hn
      linarith
  refine ⟨A.index,A.finite,A.initial_z,A.initial_speed,(fun i => (A.chart i).translate n),?_⟩
  filter_upwards [hm.eventually A.enumerate] with k hk
  intro ζ
  change ζ∈tickRoots f k t ↔ ∃ i, ζ=(A.chart i).z (k-c,t)
  rw [← tickRoots_sub_turns f k t n]
  exact hk ζ

lemma stop_decomposition (k : ℝ) (hk : Real.sin k=0) :
    ∃ n : ℤ, k=(n:ℝ)*(2*Real.pi) ∨ k=Real.pi+(n:ℝ)*(2*Real.pi) := by
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp hk
  have hdiv : m%2+2*(m/2)=m := by omega
  have hmod : m%2=0 ∨ m%2=1 := by omega
  refine ⟨m/2,?_⟩
  rcases hmod with hmod | hmod
  · left
    have h : (m:ℝ)=2*((m/2:ℤ):ℝ) := by exact_mod_cast (show m=2*(m/2) by omega)
    rw [← hm,h]
    ring
  · right
    have h : (m:ℝ)=1+2*((m/2:ℤ):ℝ) := by exact_mod_cast (show m=1+2*(m/2) by omega)
    rw [← hm,h]
    ring

end HarperSquare.StopProofs
