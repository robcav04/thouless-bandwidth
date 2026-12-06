# The Lean library

Start with [`BandLaw.lean`](BandLaw.lean): it deduces the preprint's main results
and prints their axioms. [`MAP.md`](../MAP.md) gives, for each numbered item of the
preprint, the declarations that state and prove it. Section numbers below are the
preprint's.

## Files in this folder

| Files | Contents |
|---|---|
| `BandLaw.lean` | The main results: Theorems 1.1 and 1.3 and Corollary 1.2. |
| `Core.lean` | The objects of the preprint, Sections 1–9. |
| `Energy*.lean` | The magnetic block: its Bloch decomposition, Chambers' relation and the energy level function (Section 2; Proposition 9.2). |
| `Clock.lean`, `Layers.lean` | The layered walk's clock and layers (Sections 3 and 5). |
| `Preprint*.lean`, `Interfaces.lean`, `Supplement.lean`, `Reduction.lean` | The preprint's statements, section by section: `PreprintAxial` (Section 6), `PreprintFlow`, `PreprintCircuit`, `PreprintCircuitTime` and `PreprintRotation` (Section 7), `PreprintCentral` (Section 8), `PreprintResults` (Sections 1, 3, 5, 9 and Appendix B), `PreprintSpectral` (spectral clauses), `PreprintSquareCurve` (Lemma 6.4(ii)), `PreprintHilbert` (the operator on ℓ²(ℤ²)), `PreprintExamples` (the worked examples); `Interfaces` (Proposition 6.5, Corollary B.3); `Supplement` (further assertions, including the walk's identities in Sections 3.1–3.2); `Reduction` (the printed conclusions of the main results). |
| `Parity.lean` | The parity sign of Theorem 1.3. |
| `Examples.lean` | The half-flux results of Section 4 and Examples 5.4, 7.4, 8.4 and 9.3. |
| `SiteObjects.lean` | Site laws and Green functions for Appendix A. |
| `EllipticTools.lean`, `ExteriorTools.lean`, `KernelIntegral.lean`, `MeasureTools.lean` | General tools: elliptic integrals, exterior representations, kernel integrals and measure estimates. |

## Folders

The proofs are grouped in the folders below.

| Folder | Contents |
|---|---|
| [`Foundations/`](Foundations) | The almost Mathieu operator on ℓ²(ℤ) and its spectrum. |
| [`EnergyPeriodic/`](EnergyPeriodic) | Periodic and Bloch solutions, and Chambers' reduction of the periodic transfer product. |
| [`ProveSite/`](ProveSite) | The magnetic cell's Bloch decomposition and the cut (Proposition 2.1, Lemma 2.2, Proposition 5.3). |
| [`BlockSteps/`](BlockSteps) | The magnetic block and its cut path (Proposition 2.1, Lemma 2.2, Proposition 2.3). |
| [`RowProofs/`](RowProofs) | Rows, cuts and channels (Proposition 2.3; used by the clock). |
| [`EdgeSteps/`](EdgeSteps) | Band edges in Section 2 and the band-edge results of Section 9. |
| [`ProveEdges/`](ProveEdges) | Band roots and boundary charts behind the band-edge results. |
| [`WalkSteps/`](WalkSteps) | Stopped slopes and elapsed time on the walk (Proposition 3.1, Example 3.3). |
| [`StopProofs/`](StopProofs) | The stops of the walk: analytic branches and the clock (Example 3.3, Proposition 5.5). |
| [`LayerProofs/`](LayerProofs) | The walk's layers: exchanges, chords and Fourier parity (Section 5). |
| [`TransferSteps/`](TransferSteps) | Displacements at half flux (Proposition 4.3). |
| [`MeanSteps/`](MeanSteps) | One unit of node area per axial step (Propositions 6.1–6.2, Remark 6.3). |
| [`ProveWalk/`](ProveWalk) | The momentum mean and the reflection circle (Section 6, Propositions 7.1 and 7.3, Corollary B.3). |
| [`ProveCircuit/`](ProveCircuit) | The increasing and decreasing circuits (Propositions 6.1 and 7.1). |
| [`ProveFlow/`](ProveFlow) | The complete flow on the level curve (Lemma 6.4, Proposition 7.2). |
| [`PoissonSteps/`](PoissonSteps) | The reflection circle and strip height at half flux (Example 7.4). |
| [`LayerSteps/`](LayerSteps) | The reflection circle near the centre and the Taylor cost (Propositions 8.1–8.2, Remark 8.3). |
| [`ProveRates/`](ProveRates) | Analytic implicit functions and Taylor rates (Section 8, Corollary 3.5). |
| [`MainSteps/`](MainSteps) | Steps of the main results: the L¹ estimate, Catalan sums and odd harmonics (Theorem 1.1, Corollaries 1.2 and 3.5). |
| [`ProveResults/`](ProveResults) | Whole-band rates and Corollary 9.6. |
| [`FoldProofs/`](FoldProofs) | Coarea and fibre arguments for the level coordinate (Appendix A, Section 2). |
| [`ProveSiteRes/`](ProveSiteRes) | Site observables in the level coordinate (Corollaries A.1 and A.2). |
| [`ExampleProofs/`](ExampleProofs) | Computations for the worked examples. |
| [`ProveExamples/`](ProveExamples) | The examples at fluxes 1/3 and 2/5 and with one free site. |
