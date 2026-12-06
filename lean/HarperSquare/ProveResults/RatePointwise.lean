import HarperSquare.ProveResults.RateDiskCoefficients
import HarperSquare.ProveResults.RatePoissonComparison
import HarperSquare.ProveResults.RateLog
import HarperSquare.EdgeSteps.PrintedComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

def rateLog (N : ℕ) : ℝ := 1+Real.log (N:ℝ)
def rateInteriorConstant : ℝ := 12/(1-Real.exp (-1))^2

lemma rateLog_one_le (N : ℕ) (hN : 1 ≤ N) : 1 ≤ rateLog N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hh := Real.log_nonneg hn
  dsimp [rateLog]
  linarith

lemma rateInteriorConstant_pos : 0 < rateInteriorConstant := by
  have hh : Real.exp (-1:ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  unfold rateInteriorConstant
  exact div_pos (by norm_num) (sq_pos_of_pos (by linarith))

/-- The final-rate consequence of equation (9.3), after its printed
N/sqrt(q) noise has been shown negligible using the floor relation. -/
lemma rate_interior_error (f : Flux) (N : ℕ) (hN : 2 ≤ N)
    (hfloor : N ≤ ⌊Real.log f.q/(2*Real.log (160*Lambda f))⌋₊)
    (d : ℝ) (hd : |d| < 1) (hs : (N:ℝ)⁻¹ ≤ 1-|d|) :
    |g f (diskLevel d)-M (diskLevel d)| ≤ rateInteriorConstant*
      (Real.exp (-(N:ℝ)*(1-|d|))*M (diskLevel d)+(N:ℝ)⁻¹^2) := by
  have h := EdgeSteps.rate_interior_printed f N hN hfloor d hd hs
  have hn := EdgeSteps.printed_noise_negligible f N (by omega) hfloor
  have he : Real.exp (-1:ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hp : 0 < (1-Real.exp (-1))^2 := sq_pos_of_pos (by linarith)
  have hm := reference_nonnegative (diskLevel d)
  calc
    _ ≤ (5/(1-Real.exp (-1))^2)*
        (Real.exp (-(N:ℝ)*(1-|d|))*M (diskLevel d)+(N:ℝ)⁻¹^2) :=
      h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hn) (by positivity))
    _ ≤ _ := by
      unfold rateInteriorConstant
      apply mul_le_mul_of_nonneg_right
      · exact div_le_div_of_nonneg_right (by norm_num) hp.le
      · positivity

lemma rate_interior_weighted (C : ℝ) (hC : 0 < C)
    (hM : ∀ d : ℝ, |d| < 1 → M (diskLevel d) ≤ C*(1-Real.log (1-|d|)))
    (f : Flux) (N : ℕ) (hN : 2 ≤ N)
    (hfloor : N ≤ ⌊Real.log f.q/(2*Real.log (160*Lambda f))⌋₊)
    (d : ℝ) (hd : |d| < 1) (hs : (N:ℝ)⁻¹ ≤ 1-|d|) :
    Real.sqrt (1-(diskLevel d)^2)*|g f (diskLevel d)-M (diskLevel d)| ≤
      (2*rateInteriorConstant*(C+1))*rateLog N/(N:ℝ) := by
  have hA := rateInteriorConstant_pos
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hsp : 0 < 1-|d| := by linarith
  have hs1 : 1-|d| ≤ 1 := by linarith [abs_nonneg d]
  have hlog : 1-Real.log (1-|d|) ≤ rateLog N := by
    have hh := Real.log_le_log (inv_pos.mpr hn) hs
    rw [Real.log_inv] at hh
    dsimp [rateLog]
    linarith
  have hme : M (diskLevel d) ≤ C*rateLog N :=
    (hM d hd).trans (mul_le_mul_of_nonneg_left hlog hC.le)
  have he := rate_interior_error f N hN hfloor d hd hs
  have hw := (diskLevel_scales d hd).2.2.1
  have hex := weighted_exponential N (by omega) (1-|d|) hsp.le
  have hL := rateLog_one_le N (by omega)
  have hLp : 0 < rateLog N := by linarith
  have hi : (N:ℝ)⁻¹^2 ≤ (N:ℝ)⁻¹ := by
    have hh : (N:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
    nlinarith [inv_nonneg.mpr hn.le]
  calc
    _ ≤ (2*(1-|d|))*(rateInteriorConstant*
        (Real.exp (-(N:ℝ)*(1-|d|))*M (diskLevel d)+(N:ℝ)⁻¹^2)) :=
      mul_le_mul hw he (abs_nonneg _) (by positivity)
    _ ≤ 2*rateInteriorConstant*(C*rateLog N*(N:ℝ)⁻¹+(N:ℝ)⁻¹) := by
      have h₁ := mul_le_mul_of_nonneg_left hme (Real.exp_pos (-(N:ℝ)*(1-|d|))).le
      have h₁s := mul_le_mul_of_nonneg_left h₁ hsp.le
      have h₂ := mul_le_mul_of_nonneg_left hex (show 0 ≤ C*rateLog N by positivity)
      have h₃ := mul_le_mul_of_nonneg_right hs1 (sq_nonneg ((N:ℝ)⁻¹))
      have hsum : (1-|d|)*(Real.exp (-(N:ℝ)*(1-|d|))*M (diskLevel d)+(N:ℝ)⁻¹^2) ≤
          C*rateLog N*(N:ℝ)⁻¹+(N:ℝ)⁻¹ := by nlinarith
      convert mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*rateInteriorConstant by positivity)
        using 1 <;> ring
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      have hh := mul_le_mul_of_nonneg_right hL (inv_nonneg.mpr hn.le)
      nlinarith [rateInteriorConstant_pos]

end HarperSquare.ProveResults
