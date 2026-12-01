import HarperSquare.ProveFlow.ChannelCharts
import HarperSquare.ProveFlow.StopSequences

/-! Proposition 7.2, Step 2: the channel limit argument in the compact graph
coordinates. The same row scaling proof as `channel_boundary_limits` is used. -/
noncomputable section
open Set Filter Matrix Polynomial
open scoped Topology
namespace HarperSquare.ProveFlow

theorem channel_boundary_limit_states (f : Flux) (x : ℝ) (hx : 0 < |x| ∧ |x| < 1)
    (u z : ℕ → ℂ) (u₀ : ℂ) (hu₀ : u₀ ≠ 0)
    (hu : Tendsto u atTop (𝓝 u₀))
    (heq : ∀ n, u n ≠ 0 ∧ z n ≠ 0 ∧ D f (u n) (z n) = (4*x:ℂ))
    (zeroChannel : Bool)
    (hz : Tendsto (fun n => if zeroChannel then z n else (z n)⁻¹) atTop (𝓝 0)) :
    (u₀ = Complex.I ∨ u₀ = -Complex.I) ∧
    ∃ ϖ : ℂ, ϖ ≠ 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => if zeroChannel then r (u (φ n))/z (φ n)
        else r (u (φ n))*z (φ n)) atTop (𝓝 ϖ) ∧
      channelHamiltonian f zeroChannel (u₀,ϖ) = (4*x:ℂ) := by
  -- Proposition 7.2, Step 2: use the large and small diagonal entries.
  let s : ℕ → ℂ := fun n => if zeroChannel then z n else (z n)⁻¹
  let v : ℕ → ℂ := fun n => r (u n)/s n
  let d : ℕ → ℂ := fun n => r (u n)*s n
  let a : ℕ → ℕ → ℂ := fun n j => u n+omega f^j/u n
  let b : ℕ → ℕ → ℂ := fun n j => u n+(omega f^j)⁻¹/u n
  let a₀ : ℕ → ℂ := fun j => u₀+omega f^j/u₀
  let b₀ : ℕ → ℂ := fun j => u₀+(omega f^j)⁻¹/u₀
  have hs : Tendsto s atTop (𝓝 (0:ℂ)) := hz
  have hsne (n : ℕ) : s n ≠ 0 := by
    cases zeroChannel <;> simpa [s] using (heq n).2.1
  have hr : Tendsto (fun n => r (u n)) atTop (𝓝 (r u₀)) :=
    hu.add (hu.inv₀ hu₀)
  have hd : Tendsto d atTop (𝓝 (0:ℂ)) := by simpa [d] using hr.mul hs
  have ha (j : ℕ) : Tendsto (fun n => a n j) atTop (𝓝 (a₀ j)) :=
    hu.add (tendsto_const_nhds.div hu hu₀)
  have hb (j : ℕ) : Tendsto (fun n => b n j) atTop (𝓝 (b₀ j)) :=
    hu.add (tendsto_const_nhds.div hu hu₀)
  have hrow (n j : ℕ) : Frow f (u n) (z n) (-1) j =
      ProveFlow.scalarChannel zeroChannel (a n j) (b n j) (v n) (d n) := by
    cases zeroChannel <;> ext i k <;> fin_cases i <;> fin_cases k <;>
      simp [Frow, rowOver, ProveFlow.scalarChannel, a, b, s, v, d, r, div_eq_mul_inv]
  have htrace (n : ℕ) :
      (ordered (fun j => ProveFlow.scalarChannel zeroChannel (a n j) (b n j) (v n) (d n)) f.q).trace =
        (4*x:ℂ) := by
    simpa only [D, transfer, funext (hrow n)] using (heq n).2.2
  -- A straight diagonal term cannot escape to infinity at a fixed trace.
  obtain ⟨v₀, φ, hφ, hv₀⟩ := ProveFlow.channel_trace_subsequence zeroChannel f.q f.q_pos
    a b a₀ b₀ ha hb v d 0 (4*x) hd htrace
  have hsφ := hs.comp hφ.tendsto_atTop
  have hdφ := hd.comp hφ.tendsto_atTop
  have hvr (n : ℕ) : v n*s n = r (u n) := by
    exact div_mul_cancel₀ _ (hsne n)
  have hrzero : r u₀ = 0 := by
    have hm : Tendsto (fun n => r (u (φ n))) atTop (𝓝 (0:ℂ)) := by
      simpa only [Function.comp_apply, hvr, mul_zero] using hv₀.mul hsφ
    exact tendsto_nhds_unique (hr.comp hφ.tendsto_atTop) hm
  -- Thus r → 0, so the only finite nonzero limits are u₀ = ±i.
  have huI : u₀ = Complex.I ∨ u₀ = -Complex.I := by
    apply (sq_eq_sq_iff_eq_or_eq_neg).mp
    have hm := congrArg (fun t : ℂ => t*u₀) hrzero
    simp only [r, add_mul, inv_mul_cancel₀ hu₀, zero_mul] at hm
    rw [Complex.I_sq]
    linear_combination hm
  let B : ℕ → Mat₂ ℂ := fun j => ProveFlow.scalarChannel zeroChannel (a₀ j) (b₀ j) v₀ 0
  have hrows (j : ℕ) (i k : Fin 2) :
      Tendsto (fun n => ProveFlow.scalarChannel zeroChannel (a (φ n) j) (b (φ n) j)
        (v (φ n)) (d (φ n)) i k) atTop (𝓝 (B j i k)) := by
    have haφ := (ha j).comp hφ.tendsto_atTop
    have hbφ := (hb j).comp hφ.tendsto_atTop
    cases zeroChannel <;> fin_cases i <;> fin_cases k <;>
      simp only [B, ProveFlow.scalarChannel, Bool.false_eq_true, ↓reduceIte,
        Matrix.of_apply]
    · exact hdφ
    · exact haφ
    · exact hbφ
    · exact hv₀
    · exact hv₀
    · exact haφ
    · exact hbφ
    · exact hdφ
  have htrace₀ : (ordered B f.q).trace = (4*x:ℂ) := by
    have ht := ProveFlow.trace_ordered_tendsto _ B hrows f.q
    have ht' : Tendsto
        (fun n => (ordered (fun j => ProveFlow.scalarChannel zeroChannel
          (a (φ n) j) (b (φ n) j) (v (φ n)) (d (φ n))) f.q).trace)
        atTop (𝓝 (4*x:ℂ)) := by
      simpa only [htrace] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (4*x:ℂ)) atTop (𝓝 (4*x:ℂ)))
    exact tendsto_nhds_unique ht ht'
  -- The limiting channel cannot vanish: the cut row F₀ would then vanish.
  have hvne : v₀ ≠ 0 := by
    intro hzero
    have hr' : u₀+u₀⁻¹ = 0 := hrzero
    have hcut : B 0 = 0 := by
      cases zeroChannel <;> ext i k <;> fin_cases i <;> fin_cases k <;>
        simp [B, ProveFlow.scalarChannel, a₀, b₀, hzero, hr']
    rw [ProveFlow.ordered_zero_first B hcut f.q f.q_pos] at htrace₀
    have hxne : (4*x:ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (abs_pos.mp hx.1))
    exact hxne (by simpa using htrace₀.symm)

  have hchannel : channelHamiltonian f zeroChannel (u₀,v₀) = (ordered B f.q).trace := by
    change (ordered (fun j => scalarChannel zeroChannel (a₀ j) (b₀ j) v₀ (r u₀^2/v₀)) f.q).trace = _
    simp only [hrzero,zero_pow (by norm_num : 2 ≠ 0),zero_div]
    rfl
  refine ⟨huI,v₀,hvne,φ,hφ,?_,hchannel.trans htrace₀⟩
  cases zeroChannel <;> simpa [v,s,Function.comp_def,div_eq_mul_inv] using hv₀

end HarperSquare.ProveFlow