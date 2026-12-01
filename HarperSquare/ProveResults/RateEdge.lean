import HarperSquare.ProveResults.RatePointwise

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Topology
open MeasureTheory Set Filter
namespace HarperSquare.ProveResults

lemma diskLevel_monotoneOn : MonotoneOn diskLevel (Ioo (-1:ℝ) 1) := by
  apply StrictMonoOn.monotoneOn
  apply strictMonoOn_of_deriv_pos (convex_Ioo (-1:ℝ) 1)
  · intro d hd
    exact (diskLevel_hasDerivAt d).continuousAt.continuousWithinAt
  · intro d hd
    rw [interior_Ioo] at hd
    rw [(diskLevel_hasDerivAt d).deriv]
    exact (diskLevel_scales d (abs_lt.mpr hd)).2.2.2.1

lemma diskLevel_signed (σ d : ℝ) (hσ : σ = -1 ∨ σ = 1) :
    diskLevel (σ*d) = σ*diskLevel d := by
  rcases hσ with rfl|rfl <;> unfold diskLevel <;> ring

lemma disk_reference_weighted (C : ℝ) (hC : 0 < C)
    (hM : ∀ d : ℝ, |d| < 1 → M (diskLevel d) ≤ C*(1-Real.log (1-|d|)))
    (d : ℝ) (hd : |d| < 1) :
    Real.sqrt (1-(diskLevel d)^2)*M (diskLevel d) ≤ 2*C*boundaryLog (1-|d|) := by
  have hw := (diskLevel_scales d hd).2.2.1
  have hl : 0 ≤ C*(1-Real.log (1-|d|)) := by
    have hh : Real.log (1-|d|) ≤ 0 := Real.log_nonpos (by linarith) (by linarith [abs_nonneg d])
    exact mul_nonneg hC.le (by linarith)
  calc
    _ ≤ (2*(1-|d|))*(C*(1-Real.log (1-|d|))) :=
      mul_le_mul hw (hM d hd) (reference_nonnegative _) (by positivity)
    _ = _ := by unfold boundaryLog; ring

/-- Step 4: propagate the cutoff to both signs with (2.6), and control
the reference contribution with the increasing function s log(e/s). -/
lemma rate_weighted_diameter (C : ℝ) (hC : 0 < C)
    (hM : ∀ d : ℝ, |d| < 1 → M (diskLevel d) ≤ C*(1-Real.log (1-|d|)))
    (f : Flux) (N : ℕ) (hN : 2 ≤ N)
    (hfloor : N ≤ ⌊Real.log f.q/(2*Real.log (160*Lambda f))⌋₊)
    (d : ℝ) (hd : |d| < 1) :
    Real.sqrt (1-(diskLevel d)^2)*|g f (diskLevel d)-M (diskLevel d)| ≤
      (4*rateInteriorConstant*(C+1)+6*C)*rateLog N/(N:ℝ) := by
  have hIP := rateInteriorConstant_pos
  let A := 2*rateInteriorConstant*(C+1)
  let c := 1-(N:ℝ)⁻¹
  let b := diskLevel c
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hn2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hinv : 0 < (N:ℝ)⁻¹ := inv_pos.mpr hn
  have hinvle : (N:ℝ)⁻¹ ≤ (1/2:ℝ) := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (by norm_num : (0:ℝ)<2) hn2
  have hc : 0 < c ∧ c < 1 := by dsimp [c]; constructor <;> linarith
  have hcabs : |c| < 1 := by rw [abs_of_pos hc.1]; exact hc.2
  have hb : 0 ≤ b ∧ b < 1 := by
    constructor
    · dsimp [b,diskLevel]
      exact div_nonneg (mul_nonneg (by norm_num) hc.1.le) (by positivity)
    · exact (diskLevel_mem c hcabs).2
  have hL := rateLog_one_le N (by omega)
  have hLp : 0 < rateLog N := by linarith
  have hBL : boundaryLog ((N:ℝ)⁻¹) = rateLog N/(N:ℝ) := by
    simp only [boundaryLog, Real.log_inv, rateLog, sub_neg_eq_add, div_eq_mul_inv]
    ring
  have hA : 0 < A := by dsimp [A]; positivity
  by_cases hs : (N:ℝ)⁻¹ ≤ 1-|d|
  · have hh := rate_interior_weighted C hC hM f N hN hfloor d hd hs
    apply hh.trans
    dsimp [A] at *
    apply div_le_div_of_nonneg_right _ hn.le
    apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ rateLog N)
    nlinarith [rateInteriorConstant_pos]
  have hstrip : 1-|d| < (N:ℝ)⁻¹ := lt_of_not_ge hs
  have hcut (σ : ℝ) (hσ : σ = -1 ∨ σ = 1) :
      weightedHeight f (σ*b) ≤ (A+2*C)*rateLog N/(N:ℝ) := by
    have habs : |σ*c| = c := by rcases hσ with rfl|rfl <;> simp [abs_of_pos hc.1]
    have hdc : |σ*c| < 1 := by rw [habs]; exact hc.2
    have hds : (N:ℝ)⁻¹ ≤ 1-|σ*c| := by rw [habs]; dsimp [c]; linarith
    have herr := rate_interior_weighted C hC hM f N hN hfloor (σ*c) hdc hds
    have href := disk_reference_weighted C hC hM (σ*c) hdc
    have hsc : 1-|σ*c| = (N:ℝ)⁻¹ := by rw [habs]; dsimp [c]; ring
    rw [hsc, hBL, diskLevel_signed σ c hσ] at href
    rw [diskLevel_signed σ c hσ] at herr
    have htri : g f (σ*b) ≤ |g f (σ*b)-M (σ*b)|+M (σ*b) := by
      linarith [le_abs_self (g f (σ*b)-M (σ*b))]
    have hh := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg (1-(σ*b)^2))
    change Real.sqrt (1-(σ*b)^2)*|g f (σ*b)-M (σ*b)| ≤ A*rateLog N/(N:ℝ) at herr
    change Real.sqrt (1-(σ*b)^2)*M (σ*b) ≤ 2*C*(rateLog N/(N:ℝ)) at href
    unfold weightedHeight
    calc
      _ ≤ Real.sqrt (1-(σ*b)^2)*|g f (σ*b)-M (σ*b)| +
          Real.sqrt (1-(σ*b)^2)*M (σ*b) := by simpa only [mul_add] using hh
      _ ≤ A*rateLog N/(N:ℝ)+2*C*(rateLog N/(N:ℝ)) := add_le_add herr href
      _ = _ := by ring
  obtain ⟨σ,hσ,hde⟩ : ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ d = σ*|d| := by
    by_cases hp : 0 ≤ d
    · exact ⟨1,Or.inr rfl,by simp [abs_of_nonneg hp]⟩
    · exact ⟨-1,Or.inl rfl,by simp [abs_of_neg (lt_of_not_ge hp)]⟩
  let y := diskLevel |d|
  have hy : y < 1 := (diskLevel_mem |d| (by simpa using hd)).2
  have hby : b ≤ y := by
    apply diskLevel_monotoneOn (abs_lt.mp hcabs) (by constructor <;> linarith [abs_nonneg d])
    dsimp [c]
    linarith
  have hlevel : diskLevel d = σ*y := by
    rw [hde, diskLevel_signed σ |d| hσ]
  have hprop := (Preprint.edge_propagation f).2.2.2.1 σ b y hσ hb.1 hby hy
  have hratio0 : 0 ≤ (1+y)/(1+b) :=
    div_nonneg (by linarith [hb.1]) (by linarith [hb.1])
  have hratio : (1+y)/(1+b) ≤ 2 := by
    apply (div_le_iff₀ (by linarith [hb.1] : 0 < 1+b)).mpr
    linarith
  have hheight : weightedHeight f (diskLevel d) ≤ 2*(A+2*C)*rateLog N/(N:ℝ) := by
    rw [hlevel]
    calc
      _ ≤ (1+y)/(1+b)*weightedHeight f (σ*b) := hprop
      _ ≤ (1+y)/(1+b)*((A+2*C)*rateLog N/(N:ℝ)) :=
        mul_le_mul_of_nonneg_left (hcut σ hσ) hratio0
      _ ≤ 2*((A+2*C)*rateLog N/(N:ℝ)) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := by ring
  have href := disk_reference_weighted C hC hM d hd
  have hmono := boundaryLog_monotone
    (show 1-|d| ∈ Ioc (0:ℝ) 1 by constructor <;> linarith [abs_nonneg d])
    (show (N:ℝ)⁻¹ ∈ Ioc (0:ℝ) 1 by constructor <;> linarith) hstrip.le
  have href' : Real.sqrt (1-(diskLevel d)^2)*M (diskLevel d) ≤ 2*C*rateLog N/(N:ℝ) := by
    calc
      _ ≤ 2*C*boundaryLog (1-|d|) := href
      _ ≤ 2*C*boundaryLog ((N:ℝ)⁻¹) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = _ := by rw [hBL]; ring
  have htri : |g f (diskLevel d)-M (diskLevel d)| ≤ g f (diskLevel d)+M (diskLevel d) := by
    apply abs_le.mpr
    constructor <;> linarith [density_nonnegative f (diskLevel d),reference_nonnegative (diskLevel d)]
  have hh := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg (1-(diskLevel d)^2))
  unfold weightedHeight at hheight
  calc
    _ ≤ Real.sqrt (1-(diskLevel d)^2)*g f (diskLevel d) +
        Real.sqrt (1-(diskLevel d)^2)*M (diskLevel d) := by simpa only [mul_add] using hh
    _ ≤ 2*(A+2*C)*rateLog N/(N:ℝ)+2*C*rateLog N/(N:ℝ) := add_le_add hheight href'
    _ = _ := by dsimp [A]; ring

lemma rate_weighted_supremum (C : ℝ) (hC : 0 < C)
    (hM : ∀ d : ℝ, |d| < 1 → M (diskLevel d) ≤ C*(1-Real.log (1-|d|)))
    (f : Flux) (N : ℕ) (hN : 2 ≤ N)
    (hfloor : N ≤ ⌊Real.log f.q/(2*Real.log (160*Lambda f))⌋₊) :
    weightedError f ≤ (4*rateInteriorConstant*(C+1)+6*C)*rateLog N/(N:ℝ) := by
  apply csSup_le (by exact ⟨_,0,by constructor <;> norm_num,rfl⟩)
  rintro a ⟨x,hx,rfl⟩
  obtain ⟨d,hd,rfl⟩ := (show x ∈ diskLevel '' Ioo (-1:ℝ) 1 by rw [diskLevel_image]; exact hx)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact rate_weighted_diameter C hC hM f N hN hfloor d (abs_lt.mpr hd)

end HarperSquare.ProveResults


