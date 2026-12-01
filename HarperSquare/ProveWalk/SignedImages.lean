import HarperSquare.ProveWalk.NodeNeighborhoods
import HarperSquare.ProveWalk.RootMatching

/-! Proposition 6.5, Step 2: adjoining both square-root signs
turns a permutation of complete node lists into a permutation of all
image points. Multiplicities remain indexed throughout. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter
namespace HarperSquare.ProveWalk

def signedImage (p : TimePair) (s : Bool) : TimePair := if s then -p else p

lemma signedImage_xor (p : TimePair) (s t : Bool) :
    signedImage (signedImage p s) t = signedImage p (Bool.xor t s) := by
  cases s <;> cases t <;> simp [signedImage]

lemma permutation_of_signed_pairs {ι : Type*} (A B : ι → TimePair) (σ : Equiv.Perm ι)
    (h : ∀ i, A i = B (σ i) ∨ A i = -B (σ i)) :
    ∃ π : Equiv.Perm (ι × Bool), ∀ t,
      signedImage (A t.1) t.2 = signedImage (B (π t).1) (π t).2 := by
  classical
  have hh (i : ι) : ∃ s : Bool, A i = signedImage (B (σ i)) s := by
    rcases h i with he | he
    · exact ⟨false,he⟩
    · exact ⟨true,he⟩
  choose ε hε using hh
  let π : Equiv.Perm (ι × Bool) :=
    { toFun := fun t => (σ t.1,Bool.xor t.2 (ε t.1))
      invFun := fun t => (σ.symm t.1,Bool.xor t.2 (ε (σ.symm t.1)))
      left_inv := by
        rintro ⟨i,s⟩
        simp only [Equiv.symm_apply_apply]
        cases s <;> cases he : ε i <;> simp [he]
      right_inv := by
        rintro ⟨i,s⟩
        simp only [Equiv.apply_symm_apply]
        cases s <;> cases he : ε (σ.symm i) <;> simp [he] }
  refine ⟨π,?_⟩
  rintro ⟨i,s⟩
  change signedImage (A i) s = signedImage (B (σ i)) (Bool.xor s (ε i))
  rw [hε i,signedImage_xor]

lemma wrap_pair_sign (A G a b c d : ℂ) (hG : G ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (hab : a*b = A) (hcd : c*d = A) (hba : b/a = G) (hdc : d/c = G) :
    (a,b) = (c,d) ∨ (a,b) = -(c,d) := by
  have hb : b = G*a := (div_eq_iff ha).mp hba
  have hd : d = G*c := (div_eq_iff hc).mp hdc
  have hs : a^2 = c^2 := by
    apply mul_left_cancel₀ hG
    calc
      G*a^2 = a*b := by rw [hb]; ring
      _ = A := hab
      _ = c*d := hcd.symm
      _ = G*c^2 := by rw [hd]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · exact Or.inl (Prod.ext he (by rw [hb,hd,he]))
  · exact Or.inr (Prod.ext he (by change b = -d; rw [hb,hd,he]; ring))

lemma nodePolynomial_ne_zero (f : Flux) (p : TimePair) (hp : p.1 ≠ 0 ∧ p.2 ≠ 0) :
    Preprint.nodePolynomial f p.1 p.2 ≠ 0 := by
  have hφ : ∀ j, j < f.q → omega f^j ≠ 0 := fun j _ => pow_ne_zero _ (Complex.exp_ne_zero _)
  obtain ⟨cm,cp,cz,hcm,hcp,hcz,hd⟩ := Preprint.axial_degrees (fun j => omega f^j)
    f.q f.q_pos hφ (by simp)
  have hh := hd (p.1*p.2) (p.2/p.1) (mul_ne_zero hp.1 hp.2) (div_ne_zero hp.2 hp.1)
  have hlc : (Preprint.nodePolynomial f p.1 p.2).leadingCoeff = cm := hh.2.2.1
  intro he
  rw [he,Polynomial.leadingCoeff_zero] at hlc
  exact hcm hlc.symm

lemma match_node_image_lists (f : Flux) (p : TimePair)
    (η a b θ c d : Fin (2*f.q-1) → TimePair → ℂ)
    (hA : NodeImagePacket f p η a b) (hB : NodeImagePacket f p θ c d) :
    ∃ π : Equiv.Perm (Fin (2*f.q-1) × Bool), ∀ t,
      signedImage (a t.1 p,b t.1 p) t.2 = signedImage (c (π t).1 p,d (π t).1 p) (π t).2 := by
  obtain ⟨σ,hσ⟩ := match_complete_root_lists (Preprint.nodePolynomial f p.1 p.2)
    (nodePolynomial_ne_zero f p hA.1) (fun j => η j p) (fun j => θ j p)
    hA.2.1.2.self_of_nhds hB.2.1.2.self_of_nhds
  apply permutation_of_signed_pairs (fun j => (a j p,b j p)) (fun j => (c j p,d j p)) σ
  intro j
  have hl := (hA.2.2 j).2.2.2.2.self_of_nhds
  have hr := (hB.2.2 (σ j)).2.2.2.2.self_of_nhds
  have hG : Preprint.axialGain f p.1 p.2 (η j p) ≠ 0 := by
    rw [← hl.2]
    exact div_ne_zero (hA.2.2 j).2.2.2.1 (hA.2.2 j).2.2.1
  apply wrap_pair_sign _ _ _ _ _ _ hG (hA.2.2 j).2.2.1 (hB.2.2 (σ j)).2.2.1 hl.1
  · rw [hσ j]
    exact hr.1
  · exact hl.2
  · rw [hσ j]
    exact hr.2

end HarperSquare.ProveWalk
