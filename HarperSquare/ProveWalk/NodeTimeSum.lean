import HarperSquare.PreprintAxial

/-! Proposition 6.5, Step 1: the node area identity on arbitrary
vectors, followed by cancellation of the nonzero level differential on
a transverse vector and a level-tangent vector. Time forms are supplied
by the relevant regular Hamiltonian charts. -/
set_option autoImplicit false
noncomputable section
open Matrix
open scoped BigOperators Topology
namespace HarperSquare.ProveWalk

abbrev TimePair := ℂ × ℂ

def logAreaVector (a b : TimePair → ℂ) (p v w : TimePair) : ℂ :=
  (fderiv ℂ a p v*fderiv ℂ b p w-fderiv ℂ a p w*fderiv ℂ b p v)/(a p*b p)

def logTwoForm (p v w : TimePair) : ℂ := (v.1*w.2-v.2*w.1)/(p.1*p.2)

lemma logAreaVector_eq (a b : TimePair → ℂ) (p v w : TimePair) :
    logAreaVector a b p v w = areaCoefficient a b p*(v.1*w.2-v.2*w.1) := by
  unfold logAreaVector areaCoefficient
  rw [linear_pair_apply (fderiv ℂ a p) v,linear_pair_apply (fderiv ℂ b p) w,
    linear_pair_apply (fderiv ℂ a p) w,linear_pair_apply (fderiv ℂ b p) v]
  ring

lemma return_area_vectors (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*f.q-1) → TimePair → ℂ) (hη : Preprint.NodeCharts f p η)
    (a b : Fin (2*f.q-1) → TimePair → ℂ)
    (hab : ∀ j, AnalyticAt ℂ (a j) p ∧ AnalyticAt ℂ (b j) p ∧
      a j p ≠ 0 ∧ b j p ≠ 0 ∧
      (∀ᶠ s in 𝓝 p, a j s*b j s = (η j s)^f.q ∧
        b j s/a j s = Preprint.axialGain f s.1 s.2 (η j s))) (v w : TimePair) :
    (∑ j, (logAreaVector (a j) (b j) p v w+
      logAreaVector (fun s => -a j s) (fun s => -b j s) p v w)) =
        2*(f.q:ℂ)^2*logTwoForm p v w := by
  simp_rw [logAreaVector_eq,← add_mul]
  rw [← Finset.sum_mul]
  change (∑ j, (Preprint.logArea (a j) (b j) p+
    Preprint.logArea (fun s => -a j s) (fun s => -b j s) p))*(v.1*w.2-v.2*w.1) = _
  rw [(Preprint.return_area f p hp η hη a b hab).2]
  unfold logTwoForm
  ring

/-- Multiplication by i converts the printed area identity to the
normalization used by the two elapsed-time forms. -/
lemma elapsed_node_area (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*f.q-1) → TimePair → ℂ) (hη : Preprint.NodeCharts f p η)
    (a b : Fin (2*f.q-1) → TimePair → ℂ)
    (hab : ∀ j, AnalyticAt ℂ (a j) p ∧ AnalyticAt ℂ (b j) p ∧
      a j p ≠ 0 ∧ b j p ≠ 0 ∧
      (∀ᶠ s in 𝓝 p, a j s*b j s = (η j s)^f.q ∧
        b j s/a j s = Preprint.axialGain f s.1 s.2 (η j s))) (v w : TimePair) :
    (∑ j, (Complex.I*logAreaVector (a j) (b j) p v w+
      Complex.I*logAreaVector (fun s => -a j s) (fun s => -b j s) p v w)) =
        2*(f.q:ℂ)*(Complex.I*(f.q:ℂ)*logTwoForm p v w) := by
  simp_rw [← mul_add]
  rw [← Finset.mul_sum,return_area_vectors f p hp η hη a b hab v w]
  ring

def wedgeTime (α β : TimePair →ₗ[ℂ] ℂ) (v w : TimePair) : ℂ := α v*β w-α w*β v

/-- Evaluation on a transverse vector cancels the common level
differential, leaving the asserted equality along the level curve. -/
lemma wedge_sum_pair_cancel {ι : Type*} [Fintype ι]
    (α τ : TimePair →ₗ[ℂ] ℂ) (β γ : ι → TimePair →ₗ[ℂ] ℂ) (c : ℂ)
    (hα : α ≠ 0)
    (hforms : ∀ v w, (∑ j, (wedgeTime α (β j) v w+wedgeTime α (γ j) v w)) =
      c*wedgeTime α τ v w) (v : TimePair) (hv : α v = 0) :
    (∑ j, (β j v+γ j v)) = c*τ v := by
  have hw : ∃ w, α w ≠ 0 := by
    by_contra! h
    apply hα
    apply LinearMap.ext
    intro w
    exact h w
  obtain ⟨w,hw⟩ := hw
  have he := hforms w v
  simp only [wedgeTime,hv,zero_mul,sub_zero,← mul_add,← Finset.mul_sum] at he
  apply mul_left_cancel₀ hw
  linear_combination he

/-- The time sum (6.4), conditional on the chart identities dx wedge
dτ=i*Omega for the images and dx wedge dτ_q=i*q*Omega for the source. -/
lemma node_time_sum (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0)
    (η : Fin (2*f.q-1) → TimePair → ℂ) (hη : Preprint.NodeCharts f p η)
    (a b : Fin (2*f.q-1) → TimePair → ℂ)
    (hab : ∀ j, AnalyticAt ℂ (a j) p ∧ AnalyticAt ℂ (b j) p ∧
      a j p ≠ 0 ∧ b j p ≠ 0 ∧
      (∀ᶠ s in 𝓝 p, a j s*b j s = (η j s)^f.q ∧
        b j s/a j s = Preprint.axialGain f s.1 s.2 (η j s)))
    (α τ : TimePair →ₗ[ℂ] ℂ)
    (β γ : Fin (2*f.q-1) → TimePair →ₗ[ℂ] ℂ) (hα : α ≠ 0)
    (hsource : ∀ v w, wedgeTime α τ v w = Complex.I*(f.q:ℂ)*logTwoForm p v w)
    (hβ : ∀ j v w, wedgeTime α (β j) v w = Complex.I*logAreaVector (a j) (b j) p v w)
    (hγ : ∀ j v w, wedgeTime α (γ j) v w =
      Complex.I*logAreaVector (fun s => -a j s) (fun s => -b j s) p v w)
    (v : TimePair) (hv : α v = 0) : (∑ j, (β j v+γ j v)) = 2*(f.q:ℂ)*τ v := by
  apply wedge_sum_pair_cancel α τ β γ (2*(f.q:ℂ)) hα ?_ v hv
  intro x y
  simp_rw [hβ,hγ,hsource]
  exact elapsed_node_area f p hp η hη a b hab x y

end HarperSquare.ProveWalk

