import HarperSquare.Core
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Sort

/-! §3.2, before Proposition 3.1: consecutive simple real zeros
have opposite derivative signs. Pairing the 2q ordered zeros counts q
slopes of either sign. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open Filter Set
namespace HarperSquare.WalkSteps

lemma positive_derivatives_force_zero (F : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (hc : ContinuousOn F (Icc a b)) (ha : F a=0) (hb : F b=0)
    (hda : 0<deriv F a) (hdb : 0<deriv F b) :
    ∃ c∈Ioo a b, F c=0 := by
  let m := (a+b)/2
  have ham : a<m := by dsimp [m]; linarith
  have hmb : m<b := by dsimp [m]; linarith
  have hsa := eventually_nhdsWithin_sign_eq_of_deriv_pos hda ha
  have hsb := eventually_nhdsWithin_sign_eq_of_deriv_pos hdb hb
  have hla : ∀ᶠ y in 𝓝[>] a, y<m :=
    (eventually_lt_nhds ham).filter_mono nhdsWithin_le_nhds
  have hlb : ∀ᶠ y in 𝓝[<] b, m<y :=
    (eventually_gt_nhds hmb).filter_mono nhdsWithin_le_nhds
  have hna : ∀ᶠ y in 𝓝[>] a, a<y := self_mem_nhdsWithin
  have hnb : ∀ᶠ y in 𝓝[<] b, y<b := self_mem_nhdsWithin
  obtain ⟨y,hyS,hyA,hyM⟩ := ((hsa.filter_mono nhdsWithin_le_nhds).and
    (hna.and hla)).exists
  obtain ⟨z,hzS,hzB,hzM⟩ := ((hsb.filter_mono nhdsWithin_le_nhds).and
    (hnb.and hlb)).exists
  have hy : a<y := hyA
  have hz : z<b := hzB
  rw [sign_pos (sub_pos.mpr hy)] at hyS
  rw [sign_neg (sub_neg.mpr hz)] at hzS
  have hypos : 0<F y := sign_eq_one_iff.mp hyS
  have hzneg : F z<0 := sign_eq_neg_one_iff.mp hzS
  have hyz : y<z := hyM.trans hzM
  have hc' : ContinuousOn F (Icc y z) := hc.mono (by intro w hw; constructor <;> linarith [hw.1,hw.2])
  obtain ⟨c,hc,hFc⟩ := intermediate_value_Icc' hyz.le hc' ⟨hzneg.le,hypos.le⟩
  exact ⟨c,⟨by linarith [hc.1],by linarith [hc.2]⟩,hFc⟩

lemma consecutive_derivatives (F : ℝ → ℝ) (a b : ℝ) (hab : a<b)
    (hc : ContinuousOn F (Icc a b)) (ha : F a=0) (hb : F b=0)
    (hno : ∀ c∈Ioo a b, F c≠0)
    (hda : deriv F a≠0) (hdb : deriv F b≠0) :
    deriv F a*deriv F b<0 := by
  have hn (hp : 0<deriv F a) (hq : 0<deriv F b) : False := by
    obtain ⟨c,hc,hz⟩ := positive_derivatives_force_zero F a b hab hc ha hb hp hq
    exact hno c hc hz
  have hn' (hp : deriv F a<0) (hq : deriv F b<0) : False := by
    obtain ⟨c,hc,hz⟩ := positive_derivatives_force_zero (fun x => -F x) a b hab hc.neg
      (by simp [ha]) (by simp [hb])
      (by change 0<deriv (-F) a; rw [deriv.neg]; exact neg_pos.mpr hp)
      (by change 0<deriv (-F) b; rw [deriv.neg]; exact neg_pos.mpr hq)
    apply hno c hc
    simpa using hz
  rcases hda.lt_or_gt with ha' | ha' <;> rcases hdb.lt_or_gt with hb' | hb'
  · exact (hn' ha' hb').elim
  · exact mul_neg_of_neg_of_pos ha' hb'
  · exact mul_neg_of_pos_of_neg ha' hb'
  · exact (hn ha' hb').elim

lemma paired_positive_count {ι : Type*} [Fintype ι] (v : ι × Fin 2 → ℝ)
    (hopp : ∀ i, v (i,0)*v (i,1)<0) :
    (Finset.univ.filter (fun i => 0<v i)).card=Fintype.card ι := by
  classical
  have hp (i : ι) : (if 0<v (i,0) then (1:ℕ) else 0)+
      (if 0<v (i,1) then (1:ℕ) else 0)=1 := by
    by_cases h0 : 0<v (i,0)
    · have h1 : v (i,1)<0 := by
        by_contra hn
        exact (not_lt_of_ge (mul_nonneg h0.le (le_of_not_gt hn))) (hopp i)
      simp [h0,not_lt.mpr h1.le]
    · have h1 : 0<v (i,1) := by
        by_contra hn
        exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h0) (le_of_not_gt hn))) (hopp i)
      simp [h0,h1]
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type,Fin.sum_univ_two,hp]
  simp

lemma paired_negative_count {ι : Type*} [Fintype ι] (v : ι × Fin 2 → ℝ)
    (hopp : ∀ i, v (i,0)*v (i,1)<0) :
    (Finset.univ.filter (fun i => v i<0)).card=Fintype.card ι := by
  simpa only [neg_pos] using paired_positive_count (fun i => -v i)
    (by intro i; simpa only [neg_mul_neg] using hopp i)

end HarperSquare.WalkSteps
