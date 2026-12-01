import HarperSquare.StopProofs.AnalyticBranches
import HarperSquare.StopProofs.RootImplicit

noncomputable section
open scoped Topology
open Filter Set
namespace HarperSquare.StopProofs

lemma eventually_injective_values {E : Type*} [TopologicalSpace E] {ι : Type*} [Fintype ι]
    (Z : ι → E → ℂ) (p : E) (hc : ∀ i, ContinuousAt (Z i) p)
    (hi : Function.Injective (fun i => Z i p)) :
    ∀ᶠ x in 𝓝 p, Function.Injective (fun i => Z i x) := by
  have hp : ∀ i j, ∀ᶠ x in 𝓝 p, i≠j → Z i x≠Z j x := by
    intro i j
    by_cases h : i=j
    · exact Eventually.of_forall (fun _ hn => (hn h).elim)
    · have hn : Z i p-Z j p≠0 := sub_ne_zero.mpr (fun he => h (hi he))
      exact (((hc i).sub (hc j)).eventually_ne hn).mono (fun _ hx _ => sub_ne_zero.mp hx)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hp i))] with x hx
  intro i j hij
  by_contra hne
  exact hx i j hne hij

lemma stopped_joint_injective {ι : Type*} [Fintype ι]
    (Z : ι → ℝ × ℝ → ℂ) (s : ι → ℂ) (d : ι → ℝ) (t : ℝ)
    (hZ : ∀ i, AnalyticAt ℝ (Z i) (0,t))
    (hline : ∀ i v, Z i (0,v)=s i)
    (hd : ∀ i, HasDerivAt (fun k => Z i (k,t)) (d i : ℂ) 0)
    (hinj : Function.Injective (fun i => (s i,d i))) :
    ∀ᶠ kt : ℝ × ℝ in 𝓝 (0,t), kt.1≠0 → Function.Injective (fun i => Z i kt) := by
  have hp : ∀ i j, i≠j → ∀ᶠ kt : ℝ × ℝ in 𝓝 (0,t), kt.1≠0 → Z i kt≠Z j kt := by
    intro i j hij
    by_cases hs : s i=s j
    · have hdi : d i-d j≠0 := by
        intro h
        exact hij (hinj (Prod.ext hs (sub_eq_zero.mp h)))
      let F : ℝ × ℝ → ℝ := fun kt => (Z i kt-Z j kt).re
      have hF : AnalyticAt ℝ F (0,t) := (Complex.reCLM.analyticAt _).comp ((hZ i).sub (hZ j))
      have hD : HasDerivAt (fun k => F (k,t)) (d i-d j) 0 := by
        simpa [F,Function.comp_def] using!
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ((hd i).sub (hd j))
      have hz := simple_transverse_zero F t (d i-d j) hF hD hdi
        (Eventually.of_forall (fun v => by simp [F,hline,hs]))
      filter_upwards [hz] with kt hz hk he
      exact hk (hz (by simp [F,he]))
    · have hs0 : Z i (0,t)≠Z j (0,t) := by simpa only [hline] using hs
      have h := ((hZ i).continuousAt.sub (hZ j).continuousAt).eventually_ne (sub_ne_zero.mpr hs0)
      filter_upwards [h] with kt hkt _
      exact sub_ne_zero.mp hkt
  have hall := eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    show ∀ᶠ kt : ℝ × ℝ in 𝓝 (0,t), i≠j → kt.1≠0 → Z i kt≠Z j kt from by
      by_cases h : i=j
      · exact Eventually.of_forall (fun _ hn => (hn h).elim)
      · exact (hp i j h).mono (fun _ hk _ => hk)))
  filter_upwards [hall] with kt hkt hk i j hij
  by_contra hne
  exact hkt i j hne hk hij

lemma joint_charts_enumerate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Flux) (a t : ℝ) (z₀ : ι → ℂ) (v₀ : ι → ℝ)
    (L : ∀ i, LocalClockChart f a t (z₀ i) (v₀ i))
    (hi : ∀ᶠ kt : ℝ × ℝ in 𝓝 (a,t), Real.sin kt.1≠0 → Function.Injective (fun i => (L i).z kt))
    (hc : Fintype.card ι=2*f.q) :
    ∀ᶠ kt : ℝ × ℝ in 𝓝 (a,t), Real.sin kt.1≠0 →
      tickRoots f kt.1 kt.2=Finset.univ.image (fun i => (L i).z kt) := by
  have hr := eventually_all.mpr (fun i => (L i).root)
  filter_upwards [hi,hr] with kt hi hr hk
  exact polynomial_roots_eq_image _ (Matrix.charpoly_monic _).ne_zero _ (hi hk) hr
    (by simpa only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin] using hc.symm)

end HarperSquare.StopProofs
