# Map of the preprint's numbered items to the Lean declarations

This map locates, for each numbered item of the preprint *Harper's scaled band-length density and Thouless's bandwidth limit* (29 November 2026) and each of its clauses, the Lean declarations that state it, with the steps of its proof where they are separate declarations. Links point to the declaration in this repository. Some declaration names carry an internal numbering (`prop1_…`, `prop6a_…`) that differs from the preprint's; the headings of this map give the printed numbers.

## 1.1 — Theorem: Convergence to Krasovsky's elliptic profile

| Clause | Lean declaration and location |
|---|---|
| L¹ and weighted uniform limits (`.convergence.l1`, `.convergence.weighted`) | [`density_theorem`](HarperSquare/BandLaw.lean#L14) — `HarperSquare/BandLaw.lean:14` |
| uniformity in both window endpoints | [`uniform_window_limit`](HarperSquare/PreprintResults.lean#L71) — `HarperSquare/PreprintResults.lean:71` |
| proof Step 2: weighted reference endpoint by angular dominated convergence | [`reference_weighted_endpoint_dominated`](HarperSquare/MainSteps/ReferenceEndpoint.lean#L55) — `HarperSquare/MainSteps/ReferenceEndpoint.lean:55` |
| proof Step 2: printed π L¹ error bound | [`l1_error_le_pi`](HarperSquare/MainSteps/L1Estimate.lean#L15) — `HarperSquare/MainSteps/L1Estimate.lean:15` |
| proof Step 2: density envelope from Proposition 2.3 at b=0 | [`density_envelope`](HarperSquare/MeasureTools.lean#L44) — `HarperSquare/MeasureTools.lean:44` |
| proof Step 2: bounded weighted error from density and angular reference bounds | [`weighted_error_bounded`](HarperSquare/Supplement.lean#L394) — `HarperSquare/Supplement.lean:394` |

## 1.2 — Corollary: Thouless's bandwidth limit

| Clause | Lean declaration and location |
|---|---|
| all reduced numerators, including 0/1 | [`bandwidth_uniform_reduced`](HarperSquare/BandLaw.lean#L20) — `HarperSquare/BandLaw.lean:20` |
| proof Step 3: dominated convergence of finite geometric sums | [`geometric_log_limit`](HarperSquare/MainSteps/Catalan.lean#L24) — `HarperSquare/MainSteps/Catalan.lean:24` |

## 1.3 — Theorem: Finite-period comparisons and parity sign

Printed part labels: i., ii.

| Clause | Lean declaration and location |
|---|---|
| i., ii.; symmetric-window consequence — UNCONDITIONAL fields `.comparisons.odd`, `.comparisons.even`, and `.symmetric_sign` | [`density_theorem`](HarperSquare/BandLaw.lean#L14) — `HarperSquare/BandLaw.lean:14` |
| i., ii.; total-bandwidth consequence — UNCONDITIONAL fields `.odd_strict` and `.even_strict` | [`bandwidth_theorem`](HarperSquare/BandLaw.lean#L11) — `HarperSquare/BandLaw.lean:11` |
| i., ii. — pointwise odd/even inequalities | [`prop16`](HarperSquare/Parity.lean#L369) — `HarperSquare/Parity.lean:369` |
| strict sign on every symmetric window | [`parity_integrated`](HarperSquare/Parity.lean#L431) — `HarperSquare/Parity.lean:431` |
| strict total-bandwidth sign | [`parity_bandwidth`](HarperSquare/Parity.lean#L522) — `HarperSquare/Parity.lean:522` |
| ii. — the even central level | [`prop2_central_touch`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L644) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:644` |
| (3.6), real stopped Cayley average | [`RotationCircle.real_height`](HarperSquare/Parity.lean#L44) — `HarperSquare/Parity.lean:44` |
| proof of i.: stopped Poisson kernel on the imaginary diameter | [`gain_re_imaginary`](HarperSquare/Parity.lean#L60) — `HarperSquare/Parity.lean:60` |
| (3.7), reciprocal-factor equality | [`prop16_identity`](HarperSquare/Parity.lean#L126) — `HarperSquare/Parity.lean:126` |
| (3.7), odd signed square | [`prop16_signed_square_odd`](HarperSquare/Parity.lean#L150) — `HarperSquare/Parity.lean:150` |
| (3.7), even signed square | [`prop16_signed_square_even`](HarperSquare/Parity.lean#L174) — `HarperSquare/Parity.lean:174` |

## 2.1 — Proposition: Chambers' relation and the spectrum

Numbered displays in the statement: (2.1).

| Clause | Lean declaration and location |
|---|---|
| determinant and wrap independence | [`prop1_chambers`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L64) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:64` |
| formal-amplitude lattice identity | [`prop1_operator_chambers`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L70) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:70` |
| literal ℓ²(ℤ²) operator identity and equality of its spectrum with `fullSpectrum` | [`hilbert_chambers`](HarperSquare/PreprintHilbert.lean#L134) — `HarperSquare/PreprintHilbert.lean:134` |
| monic, degree q | [`prop1_polynomial`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L83) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:83` |
| full spectral set | [`prop1_spectrum`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L75) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:75` |
| q simple real interior roots | [`prop1_simple_roots`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L107) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:107` |
| setup: the east and west hops are inverses | [`HarperSquare.east_west`](HarperSquare/EnergyAlgebra.lean#L50) — `HarperSquare/EnergyAlgebra.lean:50` |
| setup: magnetic translation preserves the east eigenlabel | [`HarperSquare.prop1_translation_preserves_east_label`](HarperSquare/Supplement.lean#L303) — `HarperSquare/Supplement.lean:303` |
| (2.2): real continuous test-function form of the density change of variables | [`HarperSquare.energy_coarea_test_of_degree`](HarperSquare/EnergyCoarea.lean#L296) — `HarperSquare/EnergyCoarea.lean:296` |
| setup: the east and west hops are inverses | [`east_west`](HarperSquare/EnergyAlgebra.lean#L50) — `HarperSquare/EnergyAlgebra.lean:50` |
| setup: finite unitary magnetic translation cycles the north labels | [`HarperSquare.BlockSteps.northBlock_translation_iterate`](HarperSquare/BlockSteps/NorthTranslation.lean#L38) — `HarperSquare/BlockSteps/NorthTranslation.lean:38` |
| setup: north-block characteristic polynomials from that unitary cycle | [`scalarHarper_north_charpoly`](HarperSquare/EnergyFull.lean#L25) — `HarperSquare/EnergyFull.lean:25` |
| setup: magnetic translation preserves the east eigenlabel | [`prop1_translation_preserves_east_label`](HarperSquare/Supplement.lean#L303) — `HarperSquare/Supplement.lean:303` |
| (2.2): real continuous test-function form of the density change of variables | [`energy_coarea_test_of_degree`](HarperSquare/EnergyCoarea.lean#L296) — `HarperSquare/EnergyCoarea.lean:296` |

The following unnumbered diagonal-gauge paragraph is covered by:

| Printed step | Lean declaration and location |
|---|---|
| literal lattice wave, anti-diagonal multiplier, two hop substitutions and east closing | [`diagonal_lattice_gauge`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L148) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:148`, using [`diagonalWave`](HarperSquare/BlockSteps/DiagonalWave.lean#L17) — `HarperSquare/BlockSteps/DiagonalWave.lean:17` |
| unitary equivalence of the reversed-basis diagonal cut and an axial block with opposite wraps | [`diagonal_cut_unitary`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L165) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:165`, using the normalized cyclic V-eigenbasis in [`cyclic_basis_unitary`](HarperSquare/BlockSteps/CyclicRepresentation.lean#L156) — `HarperSquare/BlockSteps/CyclicRepresentation.lean:156` |
| finite diagonal coordinates, multiplier and relative wrap | [`frame_row_u`, `frame_row_v`, `frame_Y_unit`, `frame_wrap`, `coordinate_period`](HarperSquare/RowProofs/PhysicalFrame.lean) |
| forward bond product | [`prop1_forward_wrap_product`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L138) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:138` |

## 2.2 — Lemma: The cut path

Printed part labels: i., ii., iii.

| Clause | Lean declaration and location |
|---|---|
| symmetric rephased bonds | [`prop1_chord_reflection`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L125) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:125` |
| i. — bond product | [`prop1_chord_product`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L118) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:118` |
| i. — corner cofactor | [`path_corner_cofactor`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L209) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:209` |
| i. — polynomial parity | [`prop1_polynomial`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L83) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:83` |
| ii. — both endpoint probabilities | [`prop1_end_probability`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L297) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:297` |
| ii. — Last–Wilkinson normalization | [`prop1_centre`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L345) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:345` |
| ii. — directed-link determinant | [`prop1_directed_link`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L329) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:329` |
| ii. — sensitivity at every simple real level | [`directed_link_sensitivity`](HarperSquare/PreprintSpectral.lean#L212) — `HarperSquare/PreprintSpectral.lean:212` |
| iii. — strict convexity, strict lower bandwidth bound, q=1, quadratic even touching | [`cut_path_strict`](HarperSquare/PreprintSpectral.lean#L185) — `HarperSquare/PreprintSpectral.lean:185` |
| iii., Step 4 final sentence — linear meeting of the two central energies in signed angle from tip chi | [`central_tied_wrap_linear`](HarperSquare/PreprintSpectral.lean#L203) — `HarperSquare/PreprintSpectral.lean:203`, proved by [`central_angle_branches`](HarperSquare/BlockSteps/CentralAngle.lean#L47) — `HarperSquare/BlockSteps/CentralAngle.lean:47` |
| iii. — odd-period lower density bound | [`prop1_odd_lower`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L408) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:408` |
| iii. — even central value and nonzero curvature | [`prop2_central_touch`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L644) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:644` |
| proof, Step 4 — Rolle exhaustion gives the unique simple critical point between the innermost roots | [`HarperSquare.ProveSite.central_gap`](HarperSquare/ProveSite/CentralPath.lean#L28) — `HarperSquare/ProveSite/CentralPath.lean:28`, using [`HarperSquare.BlockSteps.central_gap`](HarperSquare/BlockSteps/CentralRolle.lean#L32) — `HarperSquare/BlockSteps/CentralRolle.lean:32` |
| diagonal unitary rephasing of the actual cut block | [`cut_path_rephasing`](HarperSquare/PreprintSpectral.lean#L40) — `HarperSquare/PreprintSpectral.lean:40` |
| i. — both corners at arbitrary complex energy | [`path_both_corner_cofactors`](HarperSquare/PreprintSpectral.lean#L50) — `HarperSquare/PreprintSpectral.lean:50` |
| ii. — arbitrary normalized complex eigenmodes | [`cut_endpoint_probabilities_complex`](HarperSquare/PreprintSpectral.lean#L59) — `HarperSquare/PreprintSpectral.lean:59` |
| ii. — literal (0,q−1) link and complex-energy determinant | [`directed_link_complex_energy`](HarperSquare/PreprintSpectral.lean#L70) — `HarperSquare/PreprintSpectral.lean:70` |
| ii. — existence of the locally moving simple energy | [`directed_link_local_branch`](HarperSquare/PreprintSpectral.lean#L86) — `HarperSquare/PreprintSpectral.lean:86` |

## 2.3 — Proposition: Cauchy transform and edge propagation

Numbered displays in the statement: (2.4), (2.5), (2.6).

| Clause | Lean declaration and location |
|---|---|
| both symmetrically truncated Cauchy integrals, slit continuation, positive real part, Taylor bounds | [`cauchy_positive_response`](HarperSquare/PreprintSpectral.lean#L231) — `HarperSquare/PreprintSpectral.lean:231` |
| (2.5) two-level inequalities and monotonicities; (2.6) both signs σ and all 0 ≤ b ≤ y < 1; b=0 bound | [`edge_propagation`](HarperSquare/PreprintSpectral.lean#L285) — `HarperSquare/PreprintSpectral.lean:285` |

Additional Section 2 setup and proof counterparts:

| Printed step | Lean declaration and location |
|---|---|
| magnetic commutation | [`prop1_magnetic_commutation`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L56) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:56` |
| q²-cell determinant and magnetic translation | [`prop1_full_determinant`](HarperSquare/Supplement.lean#L257) — `HarperSquare/Supplement.lean:257` |
| magnetic translation and north-label cycle | [`prop1_translation`](HarperSquare/Supplement.lean#L266) — `HarperSquare/Supplement.lean:266` |
| translation commutes with east hop | [`prop1_translation_commutes_east`](HarperSquare/Supplement.lean#L297) — `HarperSquare/Supplement.lean:297` |
| translation advances north phase | [`prop1_translation_north_label`](HarperSquare/Supplement.lean#L287) — `HarperSquare/Supplement.lean:287` |
| finite band length | [`prop1_finite_length`](HarperSquare/Supplement.lean#L310) — `HarperSquare/Supplement.lean:310` |
| vertical winding phase product | [`HarperSquare.RowProofs.omega_power_sum`](HarperSquare/RowProofs/Magnetic.lean#L128) — `HarperSquare/RowProofs/Magnetic.lean:128`, used by [`vertical_cycle`](HarperSquare/BlockSteps/StraightCycles.lean#L51) — `HarperSquare/BlockSteps/StraightCycles.lean:51` |
| forward bond-factor sum | [`prop1_forward_wrap_sum`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L173) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:173` |
| opposite-wrap bond cancellation | [`prop1_forward_wrap_cancellation`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L184) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:184` |
| cancelled-wrap level | [`prop1_cancelled_wrap_level`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L194) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:194` |
| corner resolvent | [`pathResolvent`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L202) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:202` |
| corner resolvent entry q/P | [`prop1_corner_resolvent`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L222) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:222` |
| finite levels have zero measure | [`finite_level_null`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L696) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:696` |
| logarithmic curvature of P′ | [`prop1_log_concavity`](HarperSquare/Supplement.lean#L374) — `HarperSquare/Supplement.lean:374` |
| inverse branch weight convexity | [`prop1_inverse_weight_convex`](HarperSquare/Supplement.lean#L384) — `HarperSquare/Supplement.lean:384` |
| directed-link slope | [`prop1_link_slope`](HarperSquare/Supplement.lean#L338) — `HarperSquare/Supplement.lean:338` |

## 3.1 — Proposition: Stopped slopes measure energy

| Clause | Lean declaration and location |
|---|---|
| zero stopped limit | [`prop3`](HarperSquare/Clock.lean#L1187) — `HarperSquare/Clock.lean:1187` |
| π stopped limit | [`prop7`](HarperSquare/Clock.lean#L2637) — `HarperSquare/Clock.lean:2637` |
| unique increasing branch and its limiting elapsed-time slope at each stop | [`stopped_increasing_slopes`](HarperSquare/PreprintSpectral.lean#L163) — `HarperSquare/PreprintSpectral.lean:163` |
| unconditional existence of the complete increasing-branch enumeration | [`prop7_increasing_branches`](HarperSquare/Clock.lean#L2228) — `HarperSquare/Clock.lean:2228` |
| proof: joint-branch level derivative and its first-order stopped limit | [`prop3_stop_phase_derivative`](HarperSquare/Clock.lean#L1009) — `HarperSquare/Clock.lean:1009` |
| §3.1: layer translation and its inverse | [`layer_translations_inverse`](HarperSquare/Supplement.lean#L97) — `HarperSquare/Supplement.lean:97` |
| Proof: opposite polarization invertible and analytic divided Schur complement EI−H | [`prop3_divided_block`](HarperSquare/Clock.lean#L121) — `HarperSquare/Clock.lean:121` |
| §3.1: unitary walk on square-summable finite-cell stacked states, coordinate agreement and tick Fourier symbol | [`prop3_layer_walk_hilbert`](HarperSquare/Supplement.lean#L165) — `HarperSquare/Supplement.lean:165` |

## 3.2 — Theorem: The momentum scan

Printed part labels: i., ii., iii., iv.
Numbered displays in the statement: (3.5).

| Clause | Lean declaration and location |
|---|---|
| i. — joint real analyticity, evenness, stops | [`prop7`](HarperSquare/Clock.lean#L2637) — `HarperSquare/Clock.lean:2637` |
| ii. — time and exact mean | [`mean_interface`](HarperSquare/Interfaces.lean#L25) — `HarperSquare/Interfaces.lean:25` |
| iii., (3.5) — positive compact disk measure, non-point-mass, full Poisson formula and moments | [`scan_disk_measure`](HarperSquare/PreprintResults.lean#L182) — `HarperSquare/PreprintResults.lean:182` |
| iv. — locally uniform complex-level Fourier convergence | [`local_complex_fourier`](HarperSquare/PreprintCentral.lean#L2734) — `HarperSquare/PreprintCentral.lean:2734` |
| iv.: d = \|ℓ\| + 2n, n ∈ ℕ; (8.4) — scaled Taylor support, explicit bound and exact leading Legendre coefficient | [`taylor_cost`](HarperSquare/PreprintCentral.lean#L3078) — `HarperSquare/PreprintCentral.lean:3078` |
| iv. — Legendre values at ±1 | [`prop12_legendre_endpoints`](HarperSquare/Layers.lean#L72) — `HarperSquare/Layers.lean:72` |
| iv. — even/odd Legendre values at 0 | [`prop12_legendre_centre`](HarperSquare/Layers.lean#L78) — `HarperSquare/Layers.lean:78` |
| §3.1, (3.1): matrix-exponential tick definition and its expansion | [`tick_exponential`](HarperSquare/Clock.lean#L62) — `HarperSquare/Clock.lean:62` |
| §3.1: complementary orthogonal polarisation projectors | [`prop3_polarisation_projectors`](HarperSquare/Supplement.lean#L58) — `HarperSquare/Supplement.lean:58` |
| §3.1: full stopped squares and negation by diag(I,-I), arbitrary wraps | [`tick_stopped_identities`](HarperSquare/Clock.lean#L72) — `HarperSquare/Clock.lean:72` |
| §3.2 after (3.3): scalar layer operator, translation invariance and B as its displacement matrix element | [`prop3_scan_layer_operator`](HarperSquare/Supplement.lean#L216) — `HarperSquare/Supplement.lean:216` |
| §3.2 after (3.4): zero total phase derivative from det W=1 | [`prop7_zero_complex_phase`](HarperSquare/Clock.lean#L2117) — `HarperSquare/Clock.lean:2117` |
| §3.2 after (3.3): bounded operator on actual square-summable layers and its Hilbert-space matrix elements | [`prop3_scan_hilbert_operator`](HarperSquare/Supplement.lean#L227) — `HarperSquare/Supplement.lean:227` |
| §3.2: q slopes of each sign from ordered-simple-zero derivative alternation | [`prop7_running_branch_count`](HarperSquare/Clock.lean#L1925) — `HarperSquare/Clock.lean:1925` |
| (3.4): Hamiltonian elapsed time integrated along momentum | [`elapsed`](HarperSquare/Core.lean#L179) — `HarperSquare/Core.lean:179` |
| (3.3)–(3.4): level derivative of every simple eigenphase branch | [`prop3_phase_derivative`](HarperSquare/Supplement.lean#L467) — `HarperSquare/Supplement.lean:467` |
| (3.2): tied-wrap tick characteristic determinant identity | [`prop3_tied_chambers`](HarperSquare/Supplement.lean#L451) — `HarperSquare/Supplement.lean:451` |

## 3.3 — Example: One free site: level curve, elapsed time, and disk measure

| Clause | Lean declaration and location |
|---|---|
| free-square level equation | [`prop3_one_site_dispersion`](HarperSquare/Clock.lean#L428) — `HarperSquare/Clock.lean:428` |
| one-site elapsed velocity | [`prop3_one_site_speed`](HarperSquare/Clock.lean#L459) — `HarperSquare/Clock.lean:459` |
| swapped circle, complete disk image, one-channel states | [`one_site_circle`](HarperSquare/PreprintExamples.lean#L34) — `HarperSquare/PreprintExamples.lean:34` |
| pointwise kernel algebra, angular integral and elliptic period | [`one_site_poisson`](HarperSquare/PreprintExamples.lean#L163) — `HarperSquare/PreprintExamples.lean:163` |
| uniform cubic remainder | [`one_site_disk_jet`](HarperSquare/PreprintExamples.lean#L241) — `HarperSquare/PreprintExamples.lean:241` |
| one-site elapsed velocity on the complete continued branch, including stops | [`prop3_one_site_branch_speed`](HarperSquare/Clock.lean#L2279) — `HarperSquare/Clock.lean:2279` |
| Hamiltonian elapsed time on the swapped circle, with both resolved channel charts | [`one_site_elapsed_time`](HarperSquare/PreprintExamples.lean#L134) — `HarperSquare/PreprintExamples.lean:134` |
| Poisson kernel against the actual Hamiltonian elapsed-time differential | [`one_site_elapsed_poisson`](HarperSquare/PreprintExamples.lean#L227) — `HarperSquare/PreprintExamples.lean:227` |
| §3.1 free-site primer: trace and full-turn elliptic time | [`prop3_one_site`](HarperSquare/Clock.lean#L421) — `HarperSquare/Clock.lean:421` |
| §3.1 free-site primer: exact eigenphase equation cos θ=x sin k | [`prop3_one_site_phase`](HarperSquare/Clock.lean#L442) — `HarperSquare/Clock.lean:442` |
| Full-turn angular elapsed-time integral equals 4K | [`StopProofs.one_site_period`](HarperSquare/StopProofs/OneSite.lean#L143) — `HarperSquare/StopProofs/OneSite.lean:143` |
| Dual Hamiltonian time form evaluated on the explicit swapped-circle tangent | [`WalkSteps.swapped_time_form`](HarperSquare/WalkSteps/OneSiteTime.lean#L97) — `HarperSquare/WalkSteps/OneSiteTime.lean:97` |

## 3.4 — Corollary: Extremal momenta of the scan

Printed part labels: i., ii.

| Clause | Lean declaration and location |
|---|---|
| i., ii. — strict odd extrema and strict even monotonicity | [`extremal_momenta`](HarperSquare/PreprintResults.lean#L439) — `HarperSquare/PreprintResults.lean:439` |

## 3.5 — Corollary: Central Taylor expansion and decay rates

Printed part labels: i., ii., iii.

| Clause | Lean declaration and location |
|---|---|
| i.–iii. — UNCONDITIONAL `.centre` fields discharge the measurement parameters in the rate helpers below | [`density_theorem`](HarperSquare/BandLaw.lean#L14) — `HarperSquare/BandLaw.lean:14` |
| i. — all fixed degrees, uniform in p | [`centre_degree_rate`](HarperSquare/Reduction.lean#L272) — `HarperSquare/Reduction.lean:272` |
| i. — improved even-degree rate | [`centre_even_degree_rate`](HarperSquare/Reduction.lean#L281) — `HarperSquare/Reduction.lean:281` |
| ii. — exact linear and quadratic coefficients | [`centre_exact`](HarperSquare/Reduction.lean#L179) — `HarperSquare/Reduction.lean:179` |
| ii. — linear coefficient c₁,q = χ/q, after the zero reference coefficient | [`density_first_centre`](HarperSquare/MainSteps/FirstCentre.lean#L30) — `HarperSquare/MainSteps/FirstCentre.lean:30` |
| iii. — odd-degree vanishing for odd q | [`centre_odd_vanish`](HarperSquare/Reduction.lean#L298) — `HarperSquare/Reduction.lean:298` |
| constant term | [`prop1_centre`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L345) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:345` |
| reference binomial series | [`reference_returns`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L689) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:689` |
| explicit reference Taylor coefficients | [`reference_taylor_coefficients`](HarperSquare/PreprintSpectral.lean#L265) — `HarperSquare/PreprintSpectral.lean:265` |
| assembled Section 8 proof inputs in level-t normalization | [`section7_measurements`](HarperSquare/ProveRates/BoundAssembly.lean#L26) — `HarperSquare/ProveRates/BoundAssembly.lean:26` |
| locally uniform complex Fourier coefficient extraction at the stop | [`stopped_coefficients`](HarperSquare/MainSteps/FourierCoefficients.lean#L71) — `HarperSquare/MainSteps/FourierCoefficients.lean:71` |

## 3.6 — Corollary: The bandwidth of the walk

| Clause | Lean declaration and location |
|---|---|
| actual angular spectral length, exact mean, both stopped limits | [`walk_bandwidth`](HarperSquare/PreprintResults.lean#L549) — `HarperSquare/PreprintResults.lean:549` |

## 4.1 — Proposition: The energies and the running scan at half flux

Numbered displays in the statement: (4.1).

| Clause | Lean declaration and location |
|---|---|
| P=E²−4 | [`prop5a_polynomial`](HarperSquare/Examples.lean#L55) — `HarperSquare/Examples.lean:55` |
| proof Step 1: centre energies and endpoint probabilities | [`prop5a_path`](HarperSquare/Examples.lean#L65) — `HarperSquare/Examples.lean:65` |
| proof Step 1: both real roots above −1 | [`prop5a_energies`](HarperSquare/Examples.lean#L114) — `HarperSquare/Examples.lean:114` |
| density above −1 | [`prop5a_density`](HarperSquare/Examples.lean#L81) — `HarperSquare/Examples.lean:81` |
| density below −1 | [`prop5a_below`](HarperSquare/Examples.lean#L106) — `HarperSquare/Examples.lean:106` |
| quartic, equivalently the displayed cos(2θ) equation | [`prop5a_quartic`](HarperSquare/Examples.lean#L156) — `HarperSquare/Examples.lean:156` |
| proof Step 2: convert the cosine equation to the displayed phase quartic | [`prop5b_phase_quartic`](HarperSquare/Examples.lean#L433) — `HarperSquare/Examples.lean:433` |
| running scan and stopped values | [`prop5a`](HarperSquare/Examples.lean#L251) — `HarperSquare/Examples.lean:251` |
| the two analytic increasing branches each contribute R/2 elapsed slope | [`prop5b_analytic_circuit`](HarperSquare/Examples.lean#L454) — `HarperSquare/Examples.lean:454` |
| analytic stopped continuation: one-turn sheet exchange and single-circuit two-turn closure | [`prop5b_analytic_circuit`](HarperSquare/Examples.lean#L454) — `HarperSquare/Examples.lean:454` |

## 4.2 — Proposition: Two-angle integral for the mean and the stops

Numbered displays in the statement: (4.2).

| Clause | Lean declaration and location |
|---|---|
| positive symmetric joint law, both marginals and conditional Poisson kernel | [`half_joint_law`](HarperSquare/PreprintExamples.lean#L325) — `HarperSquare/PreprintExamples.lean:325` |
| three stopped means and two-turn elapsed time | [`half_joint_stops`](HarperSquare/PreprintExamples.lean#L413) — `HarperSquare/PreprintExamples.lean:413` |
| explicit pushforward of R(k',4x) dk'/(2π) | [`halfDiskLaw`](HarperSquare/PreprintExamples.lean#L281) — `HarperSquare/PreprintExamples.lean:281` |
| explicit pushforward mass, Poisson formula and Fourier moments | [`half_joint_disk_law`](HarperSquare/PreprintExamples.lean#L447) — `HarperSquare/PreprintExamples.lean:447` |
| x>0: signs, straddling means, strict sum and product inequalities | [`half_joint_strict`](HarperSquare/PreprintExamples.lean#L560) — `HarperSquare/PreprintExamples.lean:560` |
| proof: E=0 at the touching side x=−1 | [`prop5a_touching_roots`](HarperSquare/Examples.lean#L130) — `HarperSquare/Examples.lean:130` |
| proof final paragraph: tangent lift, visits and elapsed stop schedule | [`prop5b_lifted_tangent`](HarperSquare/Examples.lean#L369) — `HarperSquare/Examples.lean:369`; [`prop5b_visits`](HarperSquare/Examples.lean#L362) — `HarperSquare/Examples.lean:362`; [`prop5b_time_shift`](HarperSquare/Examples.lean#L392) — `HarperSquare/Examples.lean:392`; [`prop5b_stop_schedule`](HarperSquare/Examples.lean#L406) — `HarperSquare/Examples.lean:406` |

## 4.3 — Proposition: Displacements at half flux

| Clause | Lean declaration and location |
|---|---|
| exact squared-binomial coefficients and support, in t-normalization | [`prop5c`](HarperSquare/Examples.lean#L769) — `HarperSquare/Examples.lean:769` |
| support and symmetric binomial-index convention | [`prop5c_binomial_support`](HarperSquare/Examples.lean#L725) — `HarperSquare/Examples.lean:725` |
| proof opening: explicit auxiliary-circle resolvent and uniform geometric expansion | [`prop5c_constant_term_integral`](HarperSquare/Examples.lean#L647) — `HarperSquare/Examples.lean:647`; [`prop5c_constant_term_resolvent`](HarperSquare/Examples.lean#L684) — `HarperSquare/Examples.lean:684` |
| proof: factorization and two equal binomial choices | [`TransferSteps.direct_constant_term`](HarperSquare/TransferSteps/DirectCount.lean#L59) — `HarperSquare/TransferSteps/DirectCount.lean:59`; [`TransferSteps.circle_constant_term`](HarperSquare/TransferSteps/DirectCount.lean#L86) — `HarperSquare/TransferSteps/DirectCount.lean:86`; [`TransferSteps.half_power_fourier`](HarperSquare/TransferSteps/DirectCount.lean#L125) — `HarperSquare/TransferSteps/DirectCount.lean:125` |
| exact first two error coefficients | [`prop5c_centre`](HarperSquare/Examples.lean#L806) — `HarperSquare/Examples.lean:806` |
| the two displayed O(x³) consequences | [`half_flux_jets`](HarperSquare/PreprintExamples.lean#L629) — `HarperSquare/PreprintExamples.lean:629` |

## 5.1 — Proposition: Diagonal propagation

Numbered displays in the statement: (5.1).

| Clause | Lean declaration and location |
|---|---|
| independence of nonzero diagonal multiplier Y | [`prop6a_independent`](HarperSquare/Clock.lean#L622) — `HarperSquare/Clock.lean:622` |
| reality on physical coordinates | [`prop6a_trace_real`](HarperSquare/Clock.lean#L640) — `HarperSquare/Clock.lean:640` |
| tick determinant for all wraps | [`prop6a_chambers`](HarperSquare/Clock.lean#L866) — `HarperSquare/Clock.lean:866` |
| 2q simple unit roots | [`prop6a_simple`](HarperSquare/Clock.lean#L977) — `HarperSquare/Clock.lean:977` |
| proof Step 2: cyclic trace rotation | [`prop6a_trace_rotation`](HarperSquare/Clock.lean#L627) — `HarperSquare/Clock.lean:627` |
| proof Step 3: physical trace and both multipliers | [`prop6a_physical_trace`](HarperSquare/Clock.lean#L899) — `HarperSquare/Clock.lean:899`; [`matrix2_multipliers`](HarperSquare/Clock.lean#L918) — `HarperSquare/Clock.lean:918`; [`prop6a_physical_multipliers`](HarperSquare/Clock.lean#L926) — `HarperSquare/Clock.lean:926` |
| proof Step 1: physical pulse-coordinate channel equations and period boundary data | [`prop6a_pulse_equations`](HarperSquare/Clock.lean#L502) — `HarperSquare/Clock.lean:502` |
| proof Step 1: equivalence with cleared propagation at a noncancelled bond | [`prop6a_transmit`](HarperSquare/Clock.lean#L547) — `HarperSquare/Clock.lean:547` |
| actual rational Laurent-polynomial expression | [`Dsymbol`](HarperSquare/Core.lean#L194) — `HarperSquare/Core.lean:194` |
| finite Laurent expansion in the two nonzero complex coordinates | [`period_trace_laurent`](HarperSquare/PreprintSpectral.lean#L33) — `HarperSquare/PreprintSpectral.lean:33` |

## 5.2 — Lemma: Cut factorisation and vanishing at $u = \pm i$

Numbered displays in the statement: (5.2).

| Clause | Lean declaration and location |
|---|---|
| literal cut factorization, rank-one clause, both ±i vanishing values | [`cut_factorization`](HarperSquare/PreprintSpectral.lean#L152) — `HarperSquare/PreprintSpectral.lean:152` |

## 5.3 — Proposition: Zero-level calibration: $R(k, 0) = 1$

| Clause | Lean declaration and location |
|---|---|
| R(k,0)=1, including stops, by forward-link calibration | [`calibrated_zero_scan`](HarperSquare/ProveSite/CutCalibration.lean#L227) — `HarperSquare/ProveSite/CutCalibration.lean:227` |
| cut and tied eigenphases agree, by the physical determinant | [`cut_tied_charpoly`](HarperSquare/ProveSite/CutLink.lean#L60) — `HarperSquare/ProveSite/CutLink.lean:60` |
| each normalized phase slope is the specified forward-channel probability | [`forward_channel_calibration`](HarperSquare/PreprintSpectral.lean#L132) — `HarperSquare/PreprintSpectral.lean:132` |
| Tq(0)=2π | [`zero_scan_time`](HarperSquare/PreprintSpectral.lean#L145) — `HarperSquare/PreprintSpectral.lean:145` |

## 5.4 — Example: Channel probabilities at half flux

| Clause | Lean declaration and location |
|---|---|
| four-state cut tick, including cancellation | [`prop5b_cut_tick`](HarperSquare/Examples.lean#L504) — `HarperSquare/Examples.lean:504` |
| two ticks equal minus the exchange pulse | [`prop5b_two_ticks`](HarperSquare/Examples.lean#L535) — `HarperSquare/Examples.lean:535` |
| each of all four site/channel probabilities is 1/4 | [`prop5b_four_probabilities`](HarperSquare/Examples.lean#L549) — `HarperSquare/Examples.lean:549` |
| R(k,0)=1 | [`prop5b_source`](HarperSquare/Examples.lean#L619) — `HarperSquare/Examples.lean:619` |

## 5.5 — Proposition: Reciprocity and analyticity at the stops

| Clause | Lean declaration and location |
|---|---|
| δ^q=−1 | [`reciprocity_power`](HarperSquare/StopProofs/Reciprocity.lean#L27) — `HarperSquare/StopProofs/Reciprocity.lean:27` |
| δ²ω=1 | [`reciprocity_square`](HarperSquare/StopProofs/Reciprocity.lean#L38) — `HarperSquare/StopProofs/Reciprocity.lean:38` |
| momentum reversal | [`prop7_negate_trace`](HarperSquare/Clock.lean#L1283) — `HarperSquare/Clock.lean:1283` |
| reciprocity identity | [`prop7_reciprocity`](HarperSquare/Clock.lean#L1294) — `HarperSquare/Clock.lean:1294` |
| regularity, periodicity and exchange | [`prop7`](HarperSquare/Clock.lean#L2637) — `HarperSquare/Clock.lean:2637` |
| proof Step 3: joint analytic root/time chart for a selected branch at running momentum | [`prop7_running_branch_local_analytic`](HarperSquare/Clock.lean#L1392) — `HarperSquare/Clock.lean:1392` |
| proof Step 3: complete joint root/time charts at the zero stop | [`prop7_zero_complete_charts`](HarperSquare/Clock.lean#L1567) — `HarperSquare/Clock.lean:1567` |
| proof Step 3: complete joint root/time charts at the π stop, by reciprocity | [`prop7_pi_complete_charts`](HarperSquare/Clock.lean#L1726) — `HarperSquare/Clock.lean:1726` |
| proof Step 3: complete joint root/time charts at running momentum | [`prop7_running_complete_charts`](HarperSquare/Clock.lean#L1737) — `HarperSquare/Clock.lean:1737` |
| proof Step 3: complete local chart families at every real momentum, including translated stops | [`prop7_complete_clock_charts`](HarperSquare/Clock.lean#L1766) — `HarperSquare/Clock.lean:1766` |
| proof Step 3: match a selected analytic branch to a complete joint chart by analytic uniqueness | [`StopProofs.joint_chart_of_enumeration`](HarperSquare/StopProofs/AnalyticBranches.lean#L75) — `HarperSquare/StopProofs/AnalyticBranches.lean:75` |
| proof Step 3: joint analytic chart agreeing with the continued increasing branch, including stops | [`prop7_branch_local_analytic`](HarperSquare/Clock.lean#L2258) — `HarperSquare/Clock.lean:2258` |
| proof Step 3: cycles of the finite one-turn branch permutation give finite positive-time returns | [`prop7_branch_circuit`](HarperSquare/Clock.lean#L2305) — `HarperSquare/Clock.lean:2305` |
| full uniform Fourier inversion and both stopped sums | [`full_fourier_inversion`](HarperSquare/PreprintResults.lean#L464) — `HarperSquare/PreprintResults.lean:464` |
| level parity of every Fourier coefficient | [`prop11_layer_symmetry`](HarperSquare/Layers.lean#L47) — `HarperSquare/Layers.lean:47` |
| negative Fourier coefficient conjugation; with reality gives equality | [`B_neg_conj`](HarperSquare/Supplement.lean#L322) — `HarperSquare/Supplement.lean:322` |

## 6.1 — Proposition: A backward node supplies the free wraps

Numbered displays in the statement: (6.1), (6.2).

| Clause | Lean declaration and location |
|---|---|
| two triangular updates and determinants | [`axial_updates`](HarperSquare/MeanSteps/AxialFoundation.lean#L45) — `HarperSquare/MeanSteps/AxialFoundation.lean:45` |
| unit determinant and axial Laurent trace | [`axial_trace`](HarperSquare/MeanSteps/AxialFoundation.lean#L69) — `HarperSquare/MeanSteps/AxialFoundation.lean:69` |
| nonzero surviving gain, free wraps, both square-root choices | [`free_wraps`](HarperSquare/MeanSteps/AxialFoundation.lean#L84) — `HarperSquare/MeanSteps/AxialFoundation.lean:84` |
| one-site launch: node uz and both simultaneous square-root choices | [`one_site_node_charts`](HarperSquare/ProveCircuit/Nodes.lean#L147) — `HarperSquare/ProveCircuit/Nodes.lean:147` |
| proof: finite-root Laurent continuation after clearing one monomial | [`laurent_eq_of_infinite_evaluations`](HarperSquare/ProveWalk/LaurentContinuation.lean#L57) — `HarperSquare/ProveWalk/LaurentContinuation.lean:57` |

## 6.2 — Proposition: One unit of node area per axial step

Numbered displays in the statement: (6.3).

| Clause | Lean declaration and location |
|---|---|
| cleared node polynomials, degrees, leading and constant coefficients | [`axial_degrees`](HarperSquare/MeanSteps/AxialFoundation.lean#L283) — `HarperSquare/MeanSteps/AxialFoundation.lean:283` |
| both displayed area identities on complete analytic charts, with multiplicities and both signs | [`return_area`](HarperSquare/PreprintAxial.lean#L701) — `HarperSquare/PreprintAxial.lean:701` |
| open dense analytic node/square-root chart locus (existence only) | [`node_charts_generic`](HarperSquare/PreprintCircuit.lean#L69) — `HarperSquare/PreprintCircuit.lean:69` |
| algebraic root-pair/Vieta/half-step induction and restored wrap (printed Steps 1–3) | [`field_phase_area`](HarperSquare/MeanSteps/AlgebraicArea.lean#L18) — `HarperSquare/MeanSteps/AlgebraicArea.lean:18` |
| implicit derivations and complete-root permutation invariance; descent to coefficient field | [`root_area_descends`](HarperSquare/MeanSteps/RationalContinuation.lean#L82) — `HarperSquare/MeanSteps/RationalContinuation.lean:82` |
| descended identity in the finite splitting field, retaining all multiplicities | [`phase_area_rational_identity`](HarperSquare/MeanSteps/RationalContinuation.lean#L108) — `HarperSquare/MeanSteps/RationalContinuation.lean:108` |
| specialization to the rational field C(u,z), coefficient 2q relative to d log u ∧ d log z | [`rational_node_area`](HarperSquare/MeanSteps/RationalForm.lean#L14) — `HarperSquare/MeanSteps/RationalForm.lean:14` |
| evaluate the descended identity on supplied analytic charts, including collisions | [`chart_area_from_rational`](HarperSquare/MeanSteps/ChartContinuation.lean#L17) — `HarperSquare/MeanSteps/ChartContinuation.lean:17` |
| Step 1/3: simple, square-free, and simultaneous analytic root charts | [`clearedAxial_simple_root_chart`](HarperSquare/MeanSteps/AxialFoundation.lean#L238) — `HarperSquare/MeanSteps/AxialFoundation.lean:238` |
| Step 1/3: square-free fiber and simultaneous generic analytic charts | [`clearedAxial_charts_of_separable`](HarperSquare/PreprintAxial.lean#L131) — `HarperSquare/PreprintAxial.lean:131` |
| Step 1/3: square-free fiber and simultaneous generic analytic charts | [`clearedAxial_simultaneous_charts`](HarperSquare/PreprintAxial.lean#L68) — `HarperSquare/PreprintAxial.lean:68` |
| Step 1: invertible half-step prevents an intermediate common zero | [`clearedAxial_halfstep_no_common_zero`](HarperSquare/PreprintAxial.lean#L201) — `HarperSquare/PreprintAxial.lean:201` |
| Step 1: backward and forward Vieta differentials | [`axial_backward_vieta_area`](HarperSquare/PreprintAxial.lean#L229) — `HarperSquare/PreprintAxial.lean:229` |
| Step 1: backward and forward Vieta differentials | [`axial_forward_vieta_area`](HarperSquare/PreprintAxial.lean#L259) — `HarperSquare/PreprintAxial.lean:259` |
| Step 3: one and zero half-step area increments | [`axial_first_halfstep_area`](HarperSquare/PreprintAxial.lean#L290) — `HarperSquare/PreprintAxial.lean:290` |
| Step 3: one and zero half-step area increments | [`axial_second_halfstep_area`](HarperSquare/PreprintAxial.lean#L330) — `HarperSquare/PreprintAxial.lean:330` |
| Steps 2–3: exchange roots and combine both half-steps | [`axial_root_area_exchange`](HarperSquare/PreprintAxial.lean#L374) — `HarperSquare/PreprintAxial.lean:374` |
| Steps 2–3: exchange roots and combine both half-steps | [`axial_area_induction_step`](HarperSquare/PreprintAxial.lean#L423) — `HarperSquare/PreprintAxial.lean:423` |
| Step 3: n−1 units and the restored-wrap final unit on supplied charts | [`axial_restore_wrap_area`](HarperSquare/PreprintAxial.lean#L457) — `HarperSquare/PreprintAxial.lean:457` |
| Step 3: n−1 units and the restored-wrap final unit on supplied charts | [`axial_cleared_area_count`](HarperSquare/PreprintAxial.lean#L511) — `HarperSquare/PreprintAxial.lean:511` |
| Step 3: n−1 units and the restored-wrap final unit on supplied charts | [`axial_area_from_intermediate_charts`](HarperSquare/PreprintAxial.lean#L551) — `HarperSquare/PreprintAxial.lean:551` |
| Step 1: algebraic Vieta logarithmic-area step | [`algebraic_vieta_area`](HarperSquare/ProveWalk/AlgebraicFactoredArea.lean#L43) — `HarperSquare/ProveWalk/AlgebraicFactoredArea.lean:43` |
| Step 2: exchange complete analytic root lists | [`factored_root_area_exchange`](HarperSquare/ProveWalk/FactoredRootArea.lean#L13) — `HarperSquare/ProveWalk/FactoredRootArea.lean:13` |
| Step 2: sum the displayed equal contribution of each root pair | [`root_pair_area_exchange`](HarperSquare/ProveWalk/RootPairArea.lean#L49) — `HarperSquare/ProveWalk/RootPairArea.lean:49` |
| Step 2: the displayed root-pair differential identity | [`areaCoefficient_root_pair`](HarperSquare/ProveWalk/LogarithmicArea.lean#L79) — `HarperSquare/ProveWalk/LogarithmicArea.lean:79` |
| Step 1: factor normalization and Vieta root products | [`local_vieta_product`](HarperSquare/ProveWalk/VietaArea.lean#L87) — `HarperSquare/ProveWalk/VietaArea.lean:87` |
| Step 1: factor normalization and Vieta root products | [`local_vieta_area`](HarperSquare/ProveWalk/VietaArea.lean#L105) — `HarperSquare/ProveWalk/VietaArea.lean:105` |
| Step 1: factor normalization and Vieta root products | [`factored_eval_zero`](HarperSquare/ProveWalk/VietaArea.lean#L60) — `HarperSquare/ProveWalk/VietaArea.lean:60` |
| Step 1: factor normalization and Vieta root products | [`normalized_factored_eval`](HarperSquare/ProveWalk/VietaArea.lean#L69) — `HarperSquare/ProveWalk/VietaArea.lean:69` |
| Step 3: the two half-step increments and final wrap restoration | [`first_halfstep_area`](HarperSquare/ProveWalk/HalfStepArea.lean#L27) — `HarperSquare/ProveWalk/HalfStepArea.lean:27` |
| Step 3: the two half-step increments and final wrap restoration | [`second_halfstep_area`](HarperSquare/ProveWalk/HalfStepArea.lean#L39) — `HarperSquare/ProveWalk/HalfStepArea.lean:39` |
| Step 3: the two half-step increments and final wrap restoration | [`restore_wrap_area`](HarperSquare/ProveWalk/HalfStepArea.lean#L61) — `HarperSquare/ProveWalk/HalfStepArea.lean:61` |
| Steps 1/3: d log η wedge itself (and its power) vanishes | [`areaCoefficient_self`](HarperSquare/ProveWalk/HalfStepArea.lean#L9) — `HarperSquare/ProveWalk/HalfStepArea.lean:9` |
| Steps 1/3: d log η wedge itself (and its power) vanishes | [`areaCoefficient_self_power`](HarperSquare/ProveWalk/HalfStepArea.lean#L54) — `HarperSquare/ProveWalk/HalfStepArea.lean:54` |
| Step 3: generic analytic chart assertions with multiplicities | [`axial_polynomial_generic_charts`](HarperSquare/ProveWalk/GenericRootCharts.lean#L67) — `HarperSquare/ProveWalk/GenericRootCharts.lean:67` |
| Step 3: generic analytic chart assertions with multiplicities | [`axial_polynomials_generic_charts`](HarperSquare/ProveWalk/GenericRootCharts.lean#L81) — `HarperSquare/ProveWalk/GenericRootCharts.lean:81` |

## 6.3 — Remark: The phase-free check

| Clause | Lean declaration and location |
|---|---|
| arbitrary fixed nonzero phases, normalized first phase | [`arbitrary_phase_area`](HarperSquare/PreprintAxial.lean#L593) — `HarperSquare/PreprintAxial.lean:593` |
| unrestricted first phase, θ=φ₀η and βⱼ=φⱼ/φ₀ | [`arbitrary_first_phase_area`](HarperSquare/PreprintAxial.lean#L643) — `HarperSquare/PreprintAxial.lean:643` |
| equality of original and normalized products; node and surviving gain transport | [`axial_node_gain_rescale`](HarperSquare/MeanSteps/PhaseProduct.lean#L21) — `HarperSquare/MeanSteps/PhaseProduct.lean:21` |
| straight node and Λ=±1 for all others | [`phase_free_nodes`](HarperSquare/PreprintAxial.lean#L780) — `HarperSquare/PreprintAxial.lean:780` |
| matrix interpolation formula | [`phase_free_interpolation`](HarperSquare/PreprintAxial.lean#L864) — `HarperSquare/PreprintAxial.lean:864` |
| entire straight-node area and generic simple zero | [`phase_free_straight_area`](HarperSquare/PreprintAxial.lean#L875) — `HarperSquare/PreprintAxial.lean:875` |
| each other analytic phase-free node contributes zero area, by a locally constant gain | [`phase_free_other_area`](HarperSquare/PreprintAxial.lean#L836) — `HarperSquare/PreprintAxial.lean:836` |

## 6.4 — Lemma: Global complex flow and one-site real periods

Printed part labels: i., ii.

| Clause | Lean declaration and location |
|---|---|
| i. — compact Hausdorff finite compatible holomorphic ambient charts | [`global_complex_flow`](HarperSquare/PreprintFlow.lean#L565) — `HarperSquare/PreprintFlow.lean:565` |
| i. — dual-time integral along a moving curve | [`flow_dual_time`](HarperSquare/PreprintFlow.lean#L577) — `HarperSquare/PreprintFlow.lean:577` |
| ii. — explicit two-chart compact quartic curve and holomorphic nonvanishing time form | [`one_site_compactification`](HarperSquare/PreprintSquareCurve.lean#L42) — `HarperSquare/PreprintSquareCurve.lean:42` |
| ii. — all real return times on either physical oval, including resolved boundary states | [`one_site_real_periods`](HarperSquare/PreprintFlow.lean#L1042) — `HarperSquare/PreprintFlow.lean:1042` |
| i. — dual-time integral for any finite chart subdivision | [`flow_dual_time_piecewise`](HarperSquare/PreprintCircuit.lean#L41) — `HarperSquare/PreprintCircuit.lean:41` |
| i.: shrink the finite cover and preserve its embedded level set | [`compact_chart_shrinking`](HarperSquare/ProveFlow/CompactCharts.lean#L10) — `HarperSquare/ProveFlow/CompactCharts.lean:10` |
| i.: local solution preservation by ODE uniqueness | [`closed_set_ode_invariant`](HarperSquare/ProveFlow/ODEBasics.lean#L28) — `HarperSquare/ProveFlow/ODEBasics.lean:28` |
| ii.: the one-site vector field has no stationary point at an interior nonzero level | [`freeFlux_velocity_ne_zero`](HarperSquare/ProveWalk/FreeSquareFlow.lean#L46) — `HarperSquare/ProveWalk/FreeSquareFlow.lean:46` |
| ii.: local analytic vector field and dual time form | [`freeFlux_velocity_analytic`](HarperSquare/ProveWalk/AnalyticDualTime.lean#L23) — `HarperSquare/ProveWalk/AnalyticDualTime.lean:23` |
| ii.: local analytic vector field and dual time form | [`analytic_local_dual_time`](HarperSquare/ProveWalk/AnalyticDualTime.lean#L36) — `HarperSquare/ProveWalk/AnalyticDualTime.lean:36` |
| ii.: reciprocal coordinate formula on the infinity patch | [`square_raw_false`](HarperSquare/ProveWalk/SquareRawCoordinates.lean#L43) — `HarperSquare/ProveWalk/SquareRawCoordinates.lean:43` |

## 6.5 — Proposition: The momentum mean is $M(x)$ at every flux

| Clause | Lean declaration and location |
|---|---|
| exact one-turn time 4K and normalized mean M for every interior level | [`mean_interface`](HarperSquare/Interfaces.lean#L25) — `HarperSquare/Interfaces.lean:25` |
| Step 2: complex continuation agrees with the physical rapidity | [`complexRapidity_real`](HarperSquare/ProveWalk/ComplexRapidity.lean#L15) — `HarperSquare/ProveWalk/ComplexRapidity.lean:15` |
| Steps 1–2: running physical regularity and elapsed-time velocity | [`increasing_branch_Dz_ne_zero`](HarperSquare/ProveWalk/MeanBranches.lean#L31) — `HarperSquare/ProveWalk/MeanBranches.lean:31` |
| Steps 1–2: running physical regularity and elapsed-time velocity | [`increasing_branch_velocity`](HarperSquare/ProveWalk/MeanBranches.lean#L80) — `HarperSquare/ProveWalk/MeanBranches.lean:80` |
| Steps 1–2: running physical regularity and elapsed-time velocity | [`increasing_branch_regular`](HarperSquare/ProveWalk/MeanBranches.lean#L126) — `HarperSquare/ProveWalk/MeanBranches.lean:126` |
| Step 1, (6.4): actual image dual-time forms with both signs | [`actual_node_time_forms`](HarperSquare/ProveWalk/NodeTimeCharts.lean#L56) — `HarperSquare/ProveWalk/NodeTimeCharts.lean:56` |
| Step 2, (6.4): elapsed-time sum on displaced image paths | [`shifted_node_time_sum`](HarperSquare/ProveWalk/ShiftedTimeSum.lean#L27) — `HarperSquare/ProveWalk/ShiftedTimeSum.lean:27` |
| Step 3: permutation-indexed common basing and connector cancellation | [`based_image_paths_return`](HarperSquare/ProveWalk/BasedLoops.lean#L30) — `HarperSquare/ProveWalk/BasedLoops.lean:30` |

## 7.1 — Proposition: One increasing circuit and one decreasing circuit, of $q$ turns each

| Clause | Lean declaration and location |
|---|---|
| all 2q branches, cyclic rank shift 2p, two q-turn circuits, nonzero velocities and circuit time | [`physical_circuits`](HarperSquare/PreprintCircuitTime.lean#L19) — `HarperSquare/PreprintCircuitTime.lean:19` |
| displayed composition of the two cluster reversals | [`ProveCircuit.two_rank_reversals`](HarperSquare/ProveCircuit/Ranks.lean#L11) — `HarperSquare/ProveCircuit/Ranks.lean:11` |
| q-step cyclic iteration | [`ProveCircuit.rank_iterate_mod`](HarperSquare/ProveCircuit/CircuitTurns.lean#L32) — `HarperSquare/ProveCircuit/CircuitTurns.lean:32` |
| coprimality exhausts each parity orbit | [`ProveCircuit.rank_orbit_range`](HarperSquare/ProveCircuit/CircuitTurns.lean#L40) — `HarperSquare/ProveCircuit/CircuitTurns.lean:40` |
| running analytic branches and nonzero elapsed slopes | [`prop7_running_branch_local_analytic`](HarperSquare/Clock.lean#L1392) — `HarperSquare/Clock.lean:1392` |
| analytic branches through running points and stops | [`prop7_branch_local_analytic`](HarperSquare/Clock.lean#L2258) — `HarperSquare/Clock.lean:2258` |
| complete separated charts at k=0 | [`prop7_zero_complete_charts`](HarperSquare/Clock.lean#L1567) — `HarperSquare/Clock.lean:1567` |
| complete separated charts at k=π | [`prop7_pi_complete_charts`](HarperSquare/Clock.lean#L1726) — `HarperSquare/Clock.lean:1726` |
| complete separated running charts | [`prop7_running_complete_charts`](HarperSquare/Clock.lean#L1737) — `HarperSquare/Clock.lean:1737` |
| complete local continuation of all physical branches | [`prop7_complete_clock_charts`](HarperSquare/Clock.lean#L1766) — `HarperSquare/Clock.lean:1766` |
| integral of R as summed elapsed time on increasing branches | [`ProveWalk.scan_period_as_increasing_branches`](HarperSquare/ProveWalk/MeanBranches.lean#L40) — `HarperSquare/ProveWalk/MeanBranches.lean:40` |

## 7.2 — Proposition: Complete flow on the level curve

Numbered displays in the statement: (7.1).

| Clause | Lean declaration and location |
|---|---|
| every moving meromorphic solution germ extends to all complex times | [`complete_level_flow`](HarperSquare/PreprintFlow.lean#L875) — `HarperSquare/PreprintFlow.lean:875` |
| actual channel charts and degree-q boundary polynomials | [`one_channel_charts`](HarperSquare/PreprintFlow.lean#L620) — `HarperSquare/PreprintFlow.lean:620` |
| all one-channel limiting states are finite, nonzero, and over u=±i | [`channel_boundary_limits`](HarperSquare/PreprintFlow.lean#L703) — `HarperSquare/PreprintFlow.lean:703` |
| the distinct stopped branches | [`prop3_resolved_stop`](HarperSquare/Clock.lean#L414) — `HarperSquare/Clock.lean:414` |
| literal Hamiltonian vector field | [`flowVelocity`](HarperSquare/PreprintFlow.lean#L601) — `HarperSquare/PreprintFlow.lean:601` |
| following paragraph: q=1, x=0 moving orbit u=i, w=0, ż=(1+z²)/2 | [`zero_level_moving_orbit`](HarperSquare/PreprintFlow.lean#L966) — `HarperSquare/PreprintFlow.lean:966` |
| complex analytic energy-labelled stopped branch | [`ProveFlow.ComplexStopBranch`](HarperSquare/ProveFlow/StoppedBranches.lean#L52) — `HarperSquare/ProveFlow/StoppedBranches.lean:52` |
| holomorphic continuation of the stopped branches | [`ProveFlow.complex_stop_branch`](HarperSquare/ProveFlow/StoppedBranches.lean#L60) — `HarperSquare/ProveFlow/StoppedBranches.lean:60` |
| analyticity at the stop | [`ProveFlow.stop_branch_analytic`](HarperSquare/ProveFlow/StoppedBranches.lean#L110) — `HarperSquare/ProveFlow/StoppedBranches.lean:110` |
| stopped phase | [`ProveFlow.stop_branch_zero`](HarperSquare/ProveFlow/StoppedBranches.lean#L116) — `HarperSquare/ProveFlow/StoppedBranches.lean:116` |
| energy-labelled first-order slope | [`ProveFlow.stop_branch_deriv`](HarperSquare/ProveFlow/StoppedBranches.lean#L121) — `HarperSquare/ProveFlow/StoppedBranches.lean:121` |
| separation within each stopped cluster | [`ProveFlow.stop_branch_same_cluster_ne`](HarperSquare/ProveFlow/StoppedBranches.lean#L129) — `HarperSquare/ProveFlow/StoppedBranches.lean:129` |
| separation between the stopped clusters | [`ProveFlow.stop_branch_other_cluster_ne`](HarperSquare/ProveFlow/StoppedBranches.lean#L146) — `HarperSquare/ProveFlow/StoppedBranches.lean:146` |
| root-product derivative in the nonzero stopped time form | [`ProveFlow.derivative_at_listed_root`](HarperSquare/ProveFlow/RootFactorization.lean#L14) — `HarperSquare/ProveFlow/RootFactorization.lean:14` |

## 7.3 — Proposition: Positive measure on the reflection circle

Numbered displays in the statement: (7.3).

| Clause | Lean declaration and location |
|---|---|
| existence and EVERY regular reflection-fixed initial germ | [`input_rotation_interface`](HarperSquare/PreprintRotation.lean#L14) — `HarperSquare/PreprintRotation.lean:14` |
| least period, simple actual level orbit, positive elapsed measure, support, nonconstant w, moments and full Poisson formula | [`RotationCircle`](HarperSquare/Interfaces.lean#L48) — `HarperSquare/Interfaces.lean:48` |
| two reflections and parity identities | [`reflection_identities`](HarperSquare/PreprintFlow.lean#L994) — `HarperSquare/PreprintFlow.lean:994` |
| conjugation of the actual elapsed-time area form and flow | [`reflection_area_and_velocity`](HarperSquare/PreprintCircuit.lean#L19) — `HarperSquare/PreprintCircuit.lean:19` |
| explicit unique odd reflection phase | [`odd_reflection_phase`](HarperSquare/PreprintCircuit.lean#L33) — `HarperSquare/PreprintCircuit.lean:33` |
| parity paragraph: every odd-q fixed circle passes through w=0 | [`rotation_circle_odd_zero`](HarperSquare/Interfaces.lean#L84) — `HarperSquare/Interfaces.lean:84` |
| Step 3: decreasing momentum on the lower physical boundary, through stops | [`lower_physical_boundary_decreasing`](HarperSquare/PreprintRotation.lean#L59) — `HarperSquare/PreprintRotation.lean:59` |
| Step 2: physical circuit least real period 4K | [`ProveWalk.circuit_least_period`](HarperSquare/ProveWalk/CircuitPeriodLattice.lean#L70) — `HarperSquare/ProveWalk/CircuitPeriodLattice.lean:70` |
| Step 2: elapsed-period bookkeeping | [`ProveWalk.elapsed_add_period`](HarperSquare/ProveWalk/ElapsedPeriodicity.lean#L14) — `HarperSquare/ProveWalk/ElapsedPeriodicity.lean:14` |
| Step 2: complex-time translation of the orbit coordinates | [`ProveWalk.shift_orbit_coordinates`](HarperSquare/ProveWalk/OrbitTranslation.lean#L60) — `HarperSquare/ProveWalk/OrbitTranslation.lean:60` |
| Step 1: both displayed O(A^(q−2)) remainders at fixed z | [`even_fixed_tuning_remainder`](HarperSquare/PreprintRotation.lean#L73) — `HarperSquare/PreprintRotation.lean:73` |

## 7.4 — Example: Reflection circle and strip height at half flux

| Clause | Lean declaration and location |
|---|---|
| explicit u,z,w; winding, all four derivatives, area and elapsed-time coefficient | [`half_reflection_circle`](HarperSquare/PreprintExamples.lean#L968) — `HarperSquare/PreprintExamples.lean:968` |
| real cotangent quartic velocity equation | [`prop5d_quartic`](HarperSquare/Examples.lean#L1079) — `HarperSquare/Examples.lean:1079` |
| real cotangent second-order equation | [`prop5d_cs_second_order`](HarperSquare/Examples.lean#L1045) — `HarperSquare/Examples.lean:1045` |
| actual complete level-orbit cotangent equations and turning data | [`PoissonSteps.HalfTurningOrbit.scalar_data`](HarperSquare/PoissonSteps/HalfOrbit.lean#L41) — `HarperSquare/PoissonSteps/HalfOrbit.lean:41` |
| imaginary descent in the reciprocal chart and elapsed Kperp | [`PoissonSteps.HalfTurningOrbit.vertical`](HarperSquare/PoissonSteps/HalfStrip.lean#L32) — `HarperSquare/PoissonSteps/HalfStrip.lean:32` |
| turning-point quartic reduction and matching z sign | [`PoissonSteps.half_turning_roots`](HarperSquare/PoissonSteps/HalfAlgebra.lean#L78) — `HarperSquare/PoissonSteps/HalfAlgebra.lean:78` |
| full u,z orbit identification and elapsed-time measure pushforward | [`half_reflection_elapsed_orbit`](HarperSquare/PreprintExamples.lean#L1013) — `HarperSquare/PreprintExamples.lean:1013` |
| actual complete orbit, exact strip height, both physical boundaries, and exclusion of closer physical lines | [`half_strip_height`](HarperSquare/PreprintExamples.lean#L1140) — `HarperSquare/PreprintExamples.lean:1140` |
| continued cotangent second-order equation as a meromorphic identity | [`prop5d_cs_complex_second_order`](HarperSquare/Examples.lean#L1151) — `HarperSquare/Examples.lean:1151` |
| continued cotangent equation at regular times | [`prop5d_cs_ode_at_regular`](HarperSquare/Examples.lean#L1209) — `HarperSquare/Examples.lean:1209` |
| physical normalization and reciprocal-chart imaginary descent | [`prop5d_imaginary_descent`](HarperSquare/Examples.lean#L1360) — `HarperSquare/Examples.lean:1360` |
| turning data (i,0) | [`prop5d_quarter_data`](HarperSquare/Examples.lean#L1466) — `HarperSquare/Examples.lean:1466` |
| translated scalar identity | [`prop5d_shift`](HarperSquare/Examples.lean#L1535) — `HarperSquare/Examples.lean:1535` |
| continued half-flux quartic in incident-angle coordinates | [`prop5d_input_quartic`](HarperSquare/Examples.lean#L1561) — `HarperSquare/Examples.lean:1561` |

## 8.1 — Proposition: The reflection circle near the centre

| Clause | Lean declaration and location |
|---|---|
| smooth incident matrix, regularized product, Jα(0)=1 | [`central_coordinates`](HarperSquare/PreprintCentral.lean#L286) — `HarperSquare/PreprintCentral.lean:286` |
| joint real analyticity, holomorphic level extension, uniform jets and matching actual reflection circle | [`central_graph`](HarperSquare/PreprintCentral.lean#L2456) — `HarperSquare/PreprintCentral.lean:2456` |
| specified fixed-square-root incident vector | [`LayerSteps.incidentVector`](HarperSquare/LayerSteps/IncidentLift.lean#L14) — `HarperSquare/LayerSteps/IncidentLift.lean:14` |
| literal symmetric factorization Q=f fᵀ | [`LayerSteps.incidentVector_square`](HarperSquare/LayerSteps/IncidentLift.lean#L26) — `HarperSquare/LayerSteps/IncidentLift.lean:26` |
| smooth real lift | [`LayerSteps.incidentVector_smooth`](HarperSquare/LayerSteps/IncidentLift.lean#L88) — `HarperSquare/LayerSteps/IncidentLift.lean:88` |
| full-turn sign change | [`LayerSteps.incidentVector_full_turn`](HarperSquare/LayerSteps/IncidentLift.lean#L105) — `HarperSquare/LayerSteps/IncidentLift.lean:105` |
| Euclidean unit norm | [`LayerSteps.incidentVector_euclidean_norm`](HarperSquare/LayerSteps/IncidentLift.lean#L141) — `HarperSquare/LayerSteps/IncidentLift.lean:141` |
| fixed square-root moduli | [`LayerSteps.incident_square_root_norms`](HarperSquare/LayerSteps/IncidentLift.lean#L163) — `HarperSquare/LayerSteps/IncidentLift.lean:163` |
| even half-angle formula in the printed χ convention | [`LayerSteps.incidentVector_even`](HarperSquare/LayerSteps/IncidentLift.lean#L149) — `HarperSquare/LayerSteps/IncidentLift.lean:149` |
| odd channel diagonal values and nonvanishing for C≠0 | [`LayerSteps.odd_channel_values`](HarperSquare/LayerSteps/IncidentLift.lean#L195) — `HarperSquare/LayerSteps/IncidentLift.lean:195` |
| unregularised frozen trace away from channels | [`LayerSteps.frozen_trace`](HarperSquare/LayerSteps/IncidentLift.lean#L206) — `HarperSquare/LayerSteps/IncidentLift.lean:206` |
| period-one empty-product reduction C=x for the chosen inverse | [`LayerSteps.period_one_inverse`](HarperSquare/LayerSteps/IncidentLift.lean#L182) — `HarperSquare/LayerSteps/IncidentLift.lean:182` |
| (8.1), Step 1: first linear multiplier jet −iκ_α C/q; its q=1 specialization explains Example 3.3 (general proof is the §8 boundary) | [`inputW`](HarperSquare/Core.lean#L212) — `HarperSquare/Core.lean:212` |

## 8.2 — Proposition: Taylor cost per unit of displacement

Numbered displays in the statement: (8.4).
| Clause | Lean declaration and location |
|---|---|
| locally uniform holomorphic Fourier series | [`local_complex_fourier`](HarperSquare/PreprintCentral.lean#L2734) — `HarperSquare/PreprintCentral.lean:2734` |
| exact x-normalized coefficients, parity support, explicit constants, leading Legendre values | [`taylor_cost`](HarperSquare/PreprintCentral.lean#L3078) — `HarperSquare/PreprintCentral.lean:3078` |
| coefficient integral in C | [`central_coefficient_integral`](HarperSquare/PreprintCentral.lean#L2885) — `HarperSquare/PreprintCentral.lean:2885` |
| the same estimate in t-normalization | [`prop12_bound`](HarperSquare/ProveRates/BoundAssembly.lean#L13) — `HarperSquare/ProveRates/BoundAssembly.lean:13` |
| geometric sum/angle interchange in the leading generating display | [`LayerSteps.angular_generating_sum`](HarperSquare/LayerSteps/LaplaceIntegral.lean#L26) — `HarperSquare/LayerSteps/LaplaceIntegral.lean:26` |
| evaluation of the generating integral | [`LayerSteps.generatingIntegral_value`](HarperSquare/LayerSteps/LaplaceIntegral.lean#L147) — `HarperSquare/LayerSteps/LaplaceIntegral.lean:147` |
| Legendre generating coefficients at the possible flux values of χ | [`LayerSteps.laplace_generating`](HarperSquare/LayerSteps/LaplaceGenerating.lean#L88) — `HarperSquare/LayerSteps/LaplaceGenerating.lean:88` |
| Step 2 — Laplace formula for every real parameter with absolute value at most one, by the generating display | [`LayerProofs.laplace_legendre`](HarperSquare/LayerSteps/LaplaceFormula.lean#L13) — `HarperSquare/LayerSteps/LaplaceFormula.lean:13` |
| Step 2 — the same Laplace formula in the printed sine convention and orientation | [`prop12_legendre_laplace`](HarperSquare/LayerSteps/LaplaceFormula.lean#L24) — `HarperSquare/LayerSteps/LaplaceFormula.lean:24` |
| exact minimum-index, floor-half harmonic sum and final budget | [`LayerSteps.central_chord_half_chain`](HarperSquare/LayerSteps/ChordHalf.lean#L93) — `HarperSquare/LayerSteps/ChordHalf.lean:93` |

## 8.3 — Remark: Profile convergence by summing harmonics (Theorem 1.1)

| Clause | Lean declaration and location |
|---|---|
| all four contour bounds | [`summed_harmonics`](HarperSquare/PreprintCentral.lean#L3085) — `HarperSquare/PreprintCentral.lean:3085` |
| direct O_d(rq^(1-d)/q) bound | [`summed_coefficient_rate`](HarperSquare/PreprintCentral.lean#L3409) — `HarperSquare/PreprintCentral.lean:3409` |
| fixed-degree convergence uniformly in the numerator from the summed bound | [`LayerSteps.summed_coefficient_limit`](HarperSquare/LayerSteps/SummedLimit.lean#L10) — `HarperSquare/LayerSteps/SummedLimit.lean:10` |

## 8.4 — Example: Quadratic error at flux $1/3$

| Clause | Lean declaration and location |
|---|---|
| P=E(E²−6) | [`third_polynomial`](HarperSquare/Examples.lean#L1670) — `HarperSquare/Examples.lean:1670` |
| 1/2,1/4,1/4 endpoint probabilities | [`third_end_weights`](HarperSquare/Examples.lean#L1683) — `HarperSquare/Examples.lean:1683` |
| both √3 bonds | [`third_cut_bonds`](HarperSquare/PreprintExamples.lean#L1153) — `HarperSquare/PreprintExamples.lean:1153` |
| 6r−r³ level relation | [`third_balanced_level`](HarperSquare/Examples.lean#L1692) — `HarperSquare/Examples.lean:1692` |
| r/(2x)→1/3 | [`third_balanced_share_limit`](HarperSquare/Examples.lean#L1715) — `HarperSquare/Examples.lean:1715` |
| middle-root density and both expansions | [`third_density_expansion`](HarperSquare/PreprintExamples.lean#L1170) — `HarperSquare/PreprintExamples.lean:1170` |
| quadratic error −1/36, by the independent middle-root expansion | [`third_two_steps`](HarperSquare/PreprintExamples.lean#L1227) — `HarperSquare/PreprintExamples.lean:1227` |

## 8.5 — Remark: Quartic sign reversal at flux $2/5$

| Clause | Lean declaration and location |
|---|---|
| all four bond squares, polynomial, two negative-derivative branches, coefficient reversion, exact positive quartic error, negative global error | [`two_fifths_quartic`](HarperSquare/PreprintExamples.lean#L1240) — `HarperSquare/PreprintExamples.lean:1240` |

## 9.1 — Proposition: Quantitative rates on the whole band

Numbered displays in the statement: (9.1).

| Clause | Lean declaration and location |
|---|---|
| level-disk introduction: boundary onto both cuts and infinity | [`unit_circle_boundary_onto`](HarperSquare/EdgeSteps/BoundaryCoordinates.lean#L54) — `HarperSquare/EdgeSteps/BoundaryCoordinates.lean:54` |
| N=floor(log q/(2 log(160Λ))), weighted and L¹ rates, window uniformity | [`whole_band_rates`](HarperSquare/PreprintResults.lean#L623) — `HarperSquare/PreprintResults.lean:623` |
| uniform logarithmic bandwidth rate | [`bandwidth_rate`](HarperSquare/PreprintResults.lean#L671) — `HarperSquare/PreprintResults.lean:671` |

## 9.2 — Proposition: Exterior representation and endpoint masses

Numbered displays in the statement: (9.6), (9.7).

| Clause | Lean declaration and location |
|---|---|
| preceding boundary-measure paragraph: both lifted points lie on the unit circle | [`boundary_points_unit`](HarperSquare/EdgeSteps/SymmetricLift.lean#L32) — `HarperSquare/EdgeSteps/SymmetricLift.lean:32` |
| probability, support, representation and endpoint limits | [`prop2`](HarperSquare/Energy.lean#L10) — `HarperSquare/Energy.lean:10` |
| exterior density in reciprocal level | [`fold`](HarperSquare/Core.lean#L116) — `HarperSquare/Core.lean:116` |
| exact per-touch contributions and (9.7) inner limit at each individual λ* ∈ {−1,1}; no centre or other atoms | [`touching_endpoint_masses`](HarperSquare/PreprintSpectral.lean#L307) — `HarperSquare/PreprintSpectral.lean:307` |

## 9.3 — Example: Half-flux boundary measure and bandwidth

| Clause | Lean declaration and location |
|---|---|
| explicit half-flux energies on the closed band | [`prop5a_closed_band_energies`](HarperSquare/Examples.lean#L141) — `HarperSquare/Examples.lean:141` |
| full real density | [`prop5a_density`](HarperSquare/Examples.lean#L81) — `HarperSquare/Examples.lean:81` |
| zero lower-exterior density | [`prop5a_below`](HarperSquare/Examples.lean#L106) — `HarperSquare/Examples.lean:106` |
| weighted density √(1−x) | [`prop5e_height`](HarperSquare/Examples.lean#L1573) — `HarperSquare/Examples.lean:1573` |
| √2 and 0 inner limits | [`prop5e_endpoint_heights`](HarperSquare/Examples.lean#L1616) — `HarperSquare/Examples.lean:1616` |
| atom at −1 plus explicit continuous density | [`prop5e_fold`](HarperSquare/Examples.lean#L1635) — `HarperSquare/Examples.lean:1635` |
| spectral interval | [`prop5e_spectral_interval`](HarperSquare/Examples.lean#L1645) — `HarperSquare/Examples.lean:1645` |
| 8√2 bandwidth | [`prop5e_bandwidth`](HarperSquare/Examples.lean#L1662) — `HarperSquare/Examples.lean:1662` |
| exact continuous mass and attainment of sine bound | [`half_continuous_mass`](HarperSquare/PreprintExamples.lean#L686) — `HarperSquare/PreprintExamples.lean:686` |
| numeric touch formula at E=0 | [`half_touch_mass_value`](HarperSquare/PreprintExamples.lean#L718) — `HarperSquare/PreprintExamples.lean:718` |

## 9.4 — Proposition: Exterior boundary measure for the limiting profile

Numbered displays in the statement: (9.8).

| Clause | Lean declaration and location |
|---|---|
| explicit absolutely continuous reciprocal-level measure | [`referenceFold`](HarperSquare/Core.lean#L119) — `HarperSquare/Core.lean:119` |
| probability, support, and representation | [`prop2_reference`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L675) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:675` |
| no endpoint atoms | [`prop2_reference_support_atoms`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L663) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:663` |

## 9.5 — Proposition: Motion over a wrap interval

Numbered displays in the statement: (9.9).

| Clause | Lean declaration and location |
|---|---|
| all wrap intervals, pointwise weighted bound, sine bound and strict 4π/q comparison | [`wrap_interval_bound`](HarperSquare/PreprintSpectral.lean#L337) — `HarperSquare/PreprintSpectral.lean:337` |

## 9.6 — Corollary: Vanishing tip masses, open odd-period gaps, and elementary bounds

Printed part labels: i., ii., iii.

| Clause | Lean declaration and location |
|---|---|
| i.: for each λ* ∈ {−1,1} separately — per-tip uniform limit and explicit N-rate | [`vanishing_tip_masses`](HarperSquare/PreprintResults.lean#L720) — `HarperSquare/PreprintResults.lean:720` |
| ii. — any half-side dominated by M | [`no_touch_on_lower_side`](HarperSquare/PreprintSpectral.lean#L374) — `HarperSquare/PreprintSpectral.lean:374` |
| ii., unnumbered assertion: both real inverse branches, positive inverse-slope limits and root-weight limits | [`touch_inverse_slope_limits`](HarperSquare/PreprintSpectral.lean#L435) — `HarperSquare/PreprintSpectral.lean:435` |
| ii., iii. — odd/even gap conclusions and exact elementary bandwidth equality case | [`edge_consequences`](HarperSquare/PreprintSpectral.lean#L458) — `HarperSquare/PreprintSpectral.lean:458` |

Proof-step locators for Section 9.

| Printed step | Lean counterparts |
|---|---|
| 9.1 Step 1: real Taylor coefficients | [`disk_coefficient_real`](HarperSquare/EdgeSteps/RadialProbability.lean#L13) — `HarperSquare/EdgeSteps/RadialProbability.lean:13` |
| 9.1 Step 1: finite-flux normalisation | [`fluxDisk_data`](HarperSquare/ProveResults/RatePositive.lean#L104) — `HarperSquare/ProveResults/RatePositive.lean:104`, [`referenceDisk_zero`](HarperSquare/ProveResults/RatePositive.lean#L99) — `HarperSquare/ProveResults/RatePositive.lean:99` |
| 9.1 Step 2: actual holomorphic layer extensions and summed identity | [`continuedLayer_real_germ`](HarperSquare/EdgeSteps/ComplexLayerSum.lean#L19) — `HarperSquare/EdgeSteps/ComplexLayerSum.lean:19`, [`complex_layer_sum`](HarperSquare/EdgeSteps/ComplexLayerSum.lean#L100) — `HarperSquare/EdgeSteps/ComplexLayerSum.lean:100` |
| 9.1 Step 2: double majorant, map radius, ratios and 1/q | [`real_harmonic_difference`](HarperSquare/EdgeSteps/PrintedDiskMajorant.lean#L12) — `HarperSquare/EdgeSteps/PrintedDiskMajorant.lean:12`, [`centre_double_majorant`](HarperSquare/EdgeSteps/PrintedDiskMajorant.lean#L71) — `HarperSquare/EdgeSteps/PrintedDiskMajorant.lean:71`, [`printed_level_radius`](HarperSquare/EdgeSteps/PrintedDiskMajorant.lean#L21) — `HarperSquare/EdgeSteps/PrintedDiskMajorant.lean:21`, [`printed_majorant_ratios`](HarperSquare/EdgeSteps/PrintedDiskMajorant.lean#L43) — `HarperSquare/EdgeSteps/PrintedDiskMajorant.lean:43`, [`level_double_geometric_bound`](HarperSquare/EdgeSteps/PrintedDiskMajorant.lean#L110) — `HarperSquare/EdgeSteps/PrintedDiskMajorant.lean:110`, [`level_difference_one_div_q`](HarperSquare/EdgeSteps/PrintedDiskMajorant.lean#L171) — `HarperSquare/EdgeSteps/PrintedDiskMajorant.lean:171` |
| 9.1 (9.2): exact range 1 through N and both coefficient bounds | [`printed_disk_coefficients`](HarperSquare/EdgeSteps/PrintedCoefficients.lean#L72) — `HarperSquare/EdgeSteps/PrintedCoefficients.lean:72` |
| 9.1 Step 3: radial probability and exact cosine moments | [`radial_probability`](HarperSquare/EdgeSteps/RadialProbability.lean#L48) — `HarperSquare/EdgeSteps/RadialProbability.lean:48`, [`radial_cosine_moment`](HarperSquare/EdgeSteps/RadialProbability.lean#L69) — `HarperSquare/EdgeSteps/RadialProbability.lean:69` |
| 9.1 Step 3: grouped cosine identity and common-constant cancellation | [`grouped_intensity`](HarperSquare/EdgeSteps/GroupedIntensity.lean#L12) — `HarperSquare/EdgeSteps/GroupedIntensity.lean:12`, [`grouped_intensity_real`](HarperSquare/EdgeSteps/GroupedIntensity.lean#L59) — `HarperSquare/EdgeSteps/GroupedIntensity.lean:59` |
| 9.1 Step 3: radial integral and N times coefficient error | [`grouped_radial_integral`](HarperSquare/EdgeSteps/GroupedMoments.lean#L14) — `HarperSquare/EdgeSteps/GroupedMoments.lean:14`, [`grouped_radial_difference`](HarperSquare/EdgeSteps/GroupedMoments.lean#L61) — `HarperSquare/EdgeSteps/GroupedMoments.lean:61` |
| 9.1 (9.3): N/sqrt(q) before final-rate absorption | [`rate_diameter_printed`](HarperSquare/EdgeSteps/PrintedComparison.lean#L63) — `HarperSquare/EdgeSteps/PrintedComparison.lean:63`, [`rate_interior_printed`](HarperSquare/EdgeSteps/PrintedComparison.lean#L75) — `HarperSquare/EdgeSteps/PrintedComparison.lean:75`, [`printed_noise_negligible`](HarperSquare/EdgeSteps/PrintedComparison.lean#L111) — `HarperSquare/EdgeSteps/PrintedComparison.lean:111` |
| 9.1 Step 4 (9.4): quadratic majorant and square-root split | [`quadratic_endpoint_majorant`](HarperSquare/EdgeSteps/QuadraticLog.lean#L12) — `HarperSquare/EdgeSteps/QuadraticLog.lean:12`, [`quadratic_integral_split`](HarperSquare/EdgeSteps/QuadraticLog.lean#L49) — `HarperSquare/EdgeSteps/QuadraticLog.lean:49`, [`elliptic_large_bound`](HarperSquare/EdgeSteps/QuadraticLog.lean#L87) — `HarperSquare/EdgeSteps/QuadraticLog.lean:87` |
| 9.1 Step 4: log(e/s) notation | [`log_e_div`](HarperSquare/ProveResults/RateLog.lean#L30) — `HarperSquare/ProveResults/RateLog.lean:30` |
| 9.1 Step 5: exact floor asymptotic | [`rate_floor_asymptotic`](HarperSquare/EdgeSteps/FloorAsymptotic.lean#L75) — `HarperSquare/EdgeSteps/FloorAsymptotic.lean:75` |
| Level disk: analytic inverse, bijection and Cayley relation | [`level_disk_biholomorphism`](HarperSquare/EdgeSteps/LevelDiskInverse.lean#L135) — `HarperSquare/EdgeSteps/LevelDiskInverse.lean:135`, [`level_disk_cayley`](HarperSquare/EdgeSteps/LevelDiskInverse.lean#L99) — `HarperSquare/EdgeSteps/LevelDiskInverse.lean:99` |
| Level disk: unit-circle cuts, conjugate values, reciprocal infinity and tips | [`boundary_level_denominator`](HarperSquare/EdgeSteps/BoundaryCoordinates.lean#L14) — `HarperSquare/EdgeSteps/BoundaryCoordinates.lean:14`, [`boundary_level_value`](HarperSquare/EdgeSteps/BoundaryCoordinates.lean#L22) — `HarperSquare/EdgeSteps/BoundaryCoordinates.lean:22`, [`conjugate_boundary_level`](HarperSquare/EdgeSteps/BoundaryCoordinates.lean#L30) — `HarperSquare/EdgeSteps/BoundaryCoordinates.lean:30`, [`unit_circle_boundary`](HarperSquare/EdgeSteps/BoundaryCoordinates.lean#L45) — `HarperSquare/EdgeSteps/BoundaryCoordinates.lean:45`, [`unit_circle_exterior_value`](HarperSquare/EdgeSteps/BoundaryCoordinates.lean#L60) — `HarperSquare/EdgeSteps/BoundaryCoordinates.lean:60`, [`unit_circle_infinity_iff`](HarperSquare/EdgeSteps/BoundaryCoordinates.lean#L67) — `HarperSquare/EdgeSteps/BoundaryCoordinates.lean:67`, [`reciprocal_zero_at_infinity`](HarperSquare/EdgeSteps/BoundaryCoordinates.lean#L36) — `HarperSquare/EdgeSteps/BoundaryCoordinates.lean:36`, [`boundary_tip_values`](HarperSquare/EdgeSteps/BoundaryCoordinates.lean#L39) — `HarperSquare/EdgeSteps/BoundaryCoordinates.lean:39` |
| Boundary introduction: symmetric lift, probability and merging tips | [`symmetricBoundaryLift`](HarperSquare/EdgeSteps/SymmetricLift.lean#L15) — `HarperSquare/EdgeSteps/SymmetricLift.lean:15`, [`symmetricBoundaryLift_probability`](HarperSquare/EdgeSteps/SymmetricLift.lean#L41) — `HarperSquare/EdgeSteps/SymmetricLift.lean:41`, [`boundary_points_merge_at_tips`](HarperSquare/EdgeSteps/SymmetricLift.lean#L36) — `HarperSquare/EdgeSteps/SymmetricLift.lean:36` |
| Boundary introduction: the lifted measure gives the disk Poisson integral | [`symmetric_lift_poisson`](HarperSquare/EdgeSteps/SymmetricPoisson.lean#L18) — `HarperSquare/EdgeSteps/SymmetricPoisson.lean:18` |
| Boundary introduction and following 9.4: Poisson substitution and angular Jacobian | [`boundary_poisson_kernel`](HarperSquare/EdgeSteps/BoundaryCoordinates.lean#L96) — `HarperSquare/EdgeSteps/BoundaryCoordinates.lean:96`, [`boundary_angle_jacobian`](HarperSquare/EdgeSteps/BoundaryCoordinates.lean#L85) — `HarperSquare/EdgeSteps/BoundaryCoordinates.lean:85` |
| 9.2 Step 2e: shared Rolle curvature, also used for exterior finiteness | [`touch_curvature_from_rolle`](HarperSquare/EdgeSteps/RolleCurvature.lean#L40) — `HarperSquare/EdgeSteps/RolleCurvature.lean:40` |
| 9.2 Steps 1–3: mapped contour assembly | [`contour_fold_facts`](HarperSquare/EdgeSteps/ContourRepresentation.lean#L14) — `HarperSquare/EdgeSteps/ContourRepresentation.lean:14` |
| 9.2 Step 1: band-root ratio at infinity | [`bandRoot_ratio_at_infinity`](HarperSquare/EdgeSteps/BandRootInfinity.lean#L11) — `HarperSquare/EdgeSteps/BandRootInfinity.lean:11` |
| 9.2 Step 1: exact degree-2q contour decay | [`boundary_energy_sharp_decay`](HarperSquare/EdgeSteps/SharpEnergyDecay.lean#L30) — `HarperSquare/EdgeSteps/SharpEnergyDecay.lean:30` |
| 9.2 Step 2d: explicit half-power simple-edge order | [`simple_edge_half_power_bound`](HarperSquare/EdgeSteps/SimpleEdgeOrder.lean#L65) — `HarperSquare/EdgeSteps/SimpleEdgeOrder.lean:65` |
| 9.3: numerical specialisation of the touch formula | [`half_touch_value`](HarperSquare/EdgeSteps/HalfTouch.lean#L9) — `HarperSquare/EdgeSteps/HalfTouch.lean:9` |
| 9.4: independent quarter angles, fair sign, pushforward and mass one | [`quarterAngleMeasure`](HarperSquare/EdgeSteps/SignedAngles.lean#L10) — `HarperSquare/EdgeSteps/SignedAngles.lean:10`, [`fairSignMeasure`](HarperSquare/EdgeSteps/SignedAngles.lean#L14) — `HarperSquare/EdgeSteps/SignedAngles.lean:14`, [`signedAngleValue`](HarperSquare/EdgeSteps/SignedAngles.lean#L21) — `HarperSquare/EdgeSteps/SignedAngles.lean:21`, [`signedAngleLaw`](HarperSquare/EdgeSteps/SignedAngles.lean#L24) — `HarperSquare/EdgeSteps/SignedAngles.lean:24`, [`signedAngle_probability`](HarperSquare/EdgeSteps/SignedAngles.lean#L52) — `HarperSquare/EdgeSteps/SignedAngles.lean:52`, [`fair_sign_kernel`](HarperSquare/EdgeSteps/SignedAngles.lean#L71) — `HarperSquare/EdgeSteps/SignedAngles.lean:71`, [`conditional_angle_jacobian`](HarperSquare/EdgeSteps/SignedAngles.lean#L95) — `HarperSquare/EdgeSteps/SignedAngles.lean:95` |
| 9.4: tangent integral, second-angle and full elliptic kernel average | [`tangent_quarter_integral`](HarperSquare/EdgeSteps/TangentAverage.lean#L22) — `HarperSquare/EdgeSteps/TangentAverage.lean:22`, [`second_angle_average`](HarperSquare/EdgeSteps/TangentAverage.lean#L67) — `HarperSquare/EdgeSteps/TangentAverage.lean:67`, [`two_angle_kernel_average`](HarperSquare/EdgeSteps/TangentAverage.lean#L81) — `HarperSquare/EdgeSteps/TangentAverage.lean:81` |
| 9.4: conditional radius and marginal sine substitutions | [`quarter_sine_substitution`](HarperSquare/EdgeSteps/AngleSubstitutions.lean#L10) — `HarperSquare/EdgeSteps/AngleSubstitutions.lean:10`, [`conditional_radius_substitution`](HarperSquare/EdgeSteps/AngleSubstitutions.lean#L50) — `HarperSquare/EdgeSteps/AngleSubstitutions.lean:50`, [`marginal_sine_substitution`](HarperSquare/EdgeSteps/AngleSubstitutions.lean#L97) — `HarperSquare/EdgeSteps/AngleSubstitutions.lean:97` |
| 9.4: absolutely integrable joint density and Fubini marginalisation | [`triangleDensity_integrable`](HarperSquare/EdgeSteps/TriangleKernel.lean#L64) — `HarperSquare/EdgeSteps/TriangleKernel.lean:64`, [`positive_radius_density_test`](HarperSquare/EdgeSteps/TriangleKernel.lean#L127) — `HarperSquare/EdgeSteps/TriangleKernel.lean:127` |
| 9.4: independent expectation and conditional signed density | [`signedAngle_integral`](HarperSquare/EdgeSteps/SignedLawTests.lean#L31) — `HarperSquare/EdgeSteps/SignedLawTests.lean:31`, [`conditional_signed_density_test`](HarperSquare/EdgeSteps/SignedLawTests.lean#L84) — `HarperSquare/EdgeSteps/SignedLawTests.lean:84`, [`signedAngle_positive_density_test`](HarperSquare/EdgeSteps/SignedLawTests.lean#L104) — `HarperSquare/EdgeSteps/SignedLawTests.lean:104` |
| 9.4: equality of full laws and probability from the product | [`signedAngleLaw_eq_referenceFold`](HarperSquare/EdgeSteps/ReferenceLawTests.lean#L77) — `HarperSquare/EdgeSteps/ReferenceLawTests.lean:77`, [`reference_probability`](HarperSquare/EdgeSteps/ReferenceLawTests.lean#L96) — `HarperSquare/EdgeSteps/ReferenceLawTests.lean:96` |
| 9.4: representation by the printed sign/tangent/elliptic averages | [`reference_representation`](HarperSquare/EdgeSteps/ReferenceRepresentation.lean#L44) — `HarperSquare/EdgeSteps/ReferenceRepresentation.lean:44` |
| Following 9.4: finite-flux regular upper real boundary limit | [`finite_flux_exterior_real_limit`](HarperSquare/EdgeSteps/ExteriorBoundary.lean#L124) — `HarperSquare/EdgeSteps/ExteriorBoundary.lean:124`, [`positiveResponse_regular_real_limit`](HarperSquare/EdgeSteps/ExteriorBoundary.lean#L103) — `HarperSquare/EdgeSteps/ExteriorBoundary.lean:103` |
| Following 9.4: elliptic exterior boundary counterparts | [`realBoundaryK`](HarperSquare/Supplement.lean#L583) — `HarperSquare/Supplement.lean:583`, [`complexK`](HarperSquare/Supplement.lean#L585) — `HarperSquare/Supplement.lean:585`, [`elliptic_upper_boundary`](HarperSquare/Supplement.lean#L587) — `HarperSquare/Supplement.lean:587`, [`boundary_value_profile`](HarperSquare/Supplement.lean#L594) — `HarperSquare/Supplement.lean:594` |
| Following 9.4: elliptic sine substitution and boundary limit | [`elliptic_reciprocal_substitution`](HarperSquare/EllipticTools.lean#L27) — `HarperSquare/EllipticTools.lean:27`, [`elliptic_complex_real_limit`](HarperSquare/EllipticTools.lean#L351) — `HarperSquare/EllipticTools.lean:351` |
| Following 9.4: angular change recovers both explicit densities | [`finite_boundary_density_readout`](HarperSquare/EdgeSteps/BoundaryRecovery.lean#L8) — `HarperSquare/EdgeSteps/BoundaryRecovery.lean:8`, [`reference_boundary_density_readout`](HarperSquare/EdgeSteps/BoundaryRecovery.lean#L17) — `HarperSquare/EdgeSteps/BoundaryRecovery.lean:17` |
| 9.5: all roots of minus one and the attained minimum bond | [`tied_bonds_roots`](HarperSquare/EdgeSteps/WeakestBond.lean#L21) — `HarperSquare/EdgeSteps/WeakestBond.lean:21`, [`tied_bond_minimum`](HarperSquare/EdgeSteps/WeakestBond.lean#L113) — `HarperSquare/EdgeSteps/WeakestBond.lean:113` |

## 10.1 — Optimal rate

Open question, not asserted as a theorem. The bound and sign cited in Question 10.1 are mapped under 9.1 and 1.3. Question 10.2’s proposed ordering is not assumed or proved; its finite numerical check is documented as a computational observation, not a universal mathematical theorem.

## 10.2 — The extremal numerator

Open question, not asserted as a theorem. The bound and sign cited in Question 10.1 are mapped under 9.1 and 1.3. Question 10.2’s proposed ordering is not assumed or proved; its finite numerical check is documented as a computational observation, not a universal mathematical theorem.

## A.1 — Corollary: Site density in the level coordinate

Printed part labels: i., ii.

| Clause | Lean declaration and location |
|---|---|
| i. — identification of actual site law | [`harper_site_law_moments`](HarperSquare/SiteObjects.lean#L21) — `HarperSquare/SiteObjects.lean:21` |
| literal Hilbert-space origin resolvent elements | [`site_hilbert_resolvents`](HarperSquare/SiteObjects.lean#L44) — `HarperSquare/SiteObjects.lean:44` |
| i. — pushforward under P to free-square site probability | [`ordinary_site_moments`](HarperSquare/Supplement.lean#L608) — `HarperSquare/Supplement.lean:608` |
| i. — exact probability density | [`square_site_law_density`](HarperSquare/SiteObjects.lean#L32) — `HarperSquare/SiteObjects.lean:32` |
| i., ii.; (A.1) — full signed complex free-square boundary and ordinary-energy readout | [`ordinary_site_resolvent`](HarperSquare/Supplement.lean#L618) — `HarperSquare/Supplement.lean:618` |
| proof of ii. — off-spectrum composition identity | [`site_resolvent_composition`](HarperSquare/PreprintSpectral.lean#L494) — `HarperSquare/PreprintSpectral.lean:494` |
| exception to ii. — essential t=0 exception | [`site_centre_real_parts`](HarperSquare/PreprintSpectral.lean#L504) — `HarperSquare/PreprintSpectral.lean:504` |
| proof, endpoint clarification — inner and exact vertical edge readouts | [`site_density_edges`](HarperSquare/PreprintSpectral.lean#L517) — `HarperSquare/PreprintSpectral.lean:517` |
| logarithmic centre singularity | [`site_density_centre`](HarperSquare/PreprintSpectral.lean#L534) — `HarperSquare/PreprintSpectral.lean:534` |
| Step 2: the diagonal torus map has exactly two points in every fibre | [`diagonalCover_fibre_ncard`](HarperSquare/ProveSiteRes/TorusCover.lean#L93) — `HarperSquare/ProveSiteRes/TorusCover.lean:93` |
| Step 2: each fibre is the translate of the kernel {0,(π,π)} | [`diagonalCover_two_point_fibres`](HarperSquare/ProveSiteRes/TorusCover.lean#L80) — `HarperSquare/ProveSiteRes/TorusCover.lean:80` |
| Step 1: the free-square site resolvent is the Cauchy transform of its computed density | [`HarperSquare.ProveSiteRes.square_green_density`](HarperSquare/ProveSiteRes/CentralBoundary.lean#L29) — `HarperSquare/ProveSiteRes/CentralBoundary.lean:29` |
| Step 3: unitary north-block translation supplies spectral-trace periodicity | [`north_trace_average`](HarperSquare/ProveSiteRes/MagneticMoments.lean#L51) — `HarperSquare/ProveSiteRes/MagneticMoments.lean:51` |

## A.2 — Corollary: Lyapunov height

| Clause | Lean declaration and location |
|---|---|
| actual period-transfer spectral-radius average and level dependence | [`lyapunov_level_identity`](HarperSquare/SiteObjects.lean#L57) — `HarperSquare/SiteObjects.lean:57` |
| continuity, evenness, centre, derivative, integral and edge value | [`lyapunov_height_properties`](HarperSquare/SiteObjects.lean#L65) — `HarperSquare/SiteObjects.lean:65` |
| every interval with all endpoint conventions, uniform in p and J | [`lyapunov_height_distribution`](HarperSquare/SiteObjects.lean#L82) — `HarperSquare/SiteObjects.lean:82` |

Proof-route counterparts for A.2:

| Printed step | Lean declaration and location |
|---|---|
| Step 2: tangent substitution, upper pole and transported residue | [`tangent_east_green`](HarperSquare/ProveSiteRes/TangentEast.lean#L122) — `HarperSquare/ProveSiteRes/TangentEast.lean:122`, using [`tangent_residue_via_cayley`](HarperSquare/BlockSteps/TangentContour.lean#L95) — `HarperSquare/BlockSteps/TangentContour.lean:95` |
| Step 3: compact-preimage/coarea integrability for the height window | [`energy_height_window`, `height_distribution`](HarperSquare/ProveSiteRes/HeightDistribution.lean), using [`density_integrableOn_Icc`](HarperSquare/FoldProofs/ExteriorWeight.lean#L10) — `HarperSquare/FoldProofs/ExteriorWeight.lean:10` |
| upper tangent pole and its Cayley image (used in residue transport) | [`tangent_upper_pole`](HarperSquare/ProveSiteRes/TangentEast.lean#L77) — `HarperSquare/ProveSiteRes/TangentEast.lean:77` |
| Step 1: transfer multiplier, complex seam, and Chambers trace | [`periodMatrix_trace`](HarperSquare/ProveSiteRes/Transfer.lean#L155) — `HarperSquare/ProveSiteRes/Transfer.lean:155`, using [`discriminant_from_chambers`](HarperSquare/BlockSteps/ComplexWrap.lean#L148) — `HarperSquare/BlockSteps/ComplexWrap.lean:148` |

## B.1 — Corollary: Half-band lengths from stopped slopes

| Clause | Lean declaration and location |
|---|---|
| actual stopped first-order phase slopes and both half-band lengths | [`half_window_slopes`](HarperSquare/PreprintResults.lean#L875) — `HarperSquare/PreprintResults.lean:875` |
| existence of both enumerations used to define the stopped sums | [`prop7_increasing_branches`](HarperSquare/Clock.lean#L2228) — `HarperSquare/Clock.lean:2228` |

## B.2 — Proposition: Area between levels

| Clause | Lean declaration and location |
|---|---|
| actual positive-u cylinder area, both equalities, 16G total | [`area_between_levels`](HarperSquare/PreprintResults.lean#L921) — `HarperSquare/PreprintResults.lean:921` |

## B.3 — Corollary: Constant terms of the period trace

| Clause | Lean declaration and location |
|---|---|
| proof, first displayed primitive, n₁ ≠ 0 | [`displaced_monomial_first_primitive`](HarperSquare/ProveWalk/DisplacedMonomialPrimitive.lean#L42) — `HarperSquare/ProveWalk/DisplacedMonomialPrimitive.lean:42` |
| proof, second displayed primitive, n₁ = 0 and n₂ ≠ 0 | [`displaced_monomial_second_primitive`](HarperSquare/ProveWalk/DisplacedMonomialPrimitive.lean#L59) — `HarperSquare/ProveWalk/DisplacedMonomialPrimitive.lean:59` |
| all Laurent constant coefficients and return counts | [`phase_torus_moments`](HarperSquare/Interfaces.lean#L111) — `HarperSquare/Interfaces.lean:111` |
| coefficientwise formal resolvent summed for \|t\|<4 | [`phase_torus_resolvent`](HarperSquare/Interfaces.lean#L123) — `HarperSquare/Interfaces.lean:123` |
| whole-period site Neumann series | [`ordinary_site_neumann`](HarperSquare/Supplement.lean#L634) — `HarperSquare/Supplement.lean:634` |
| literal bounded-operator site readout and all its moments | [`ordinary_site_operator_resolvent`](HarperSquare/Supplement.lean#L648) — `HarperSquare/Supplement.lean:648` |
| equality of mean with the site Green series | [`phase_torus_site_identity`](HarperSquare/Supplement.lean#L643) — `HarperSquare/Supplement.lean:643` |

Auxiliary convention: `ProveWalk.iteratedExpansion` and its rational primitive expand at u=z=0, whereas the text expands at infinity. The constant coefficient of each Laurent polynomial D^d is the same, and both logarithmic derivatives kill their own constant term in either convention. This convention is documented in the three primitive-coordinate modules.

## B.4 — Proposition: Cosine moments determined by the scan

| Clause | Lean declaration and location |
|---|---|
| for a level-independent Borel probability: local scan identity iff every cosine moment vanishes at even q, or every even cosine moment at odd q | [`scan_sampling_characterisation`](HarperSquare/PreprintResults.lean#L954) — `HarperSquare/PreprintResults.lean:954` |
| uniqueness among measures satisfying the scan identity near zero: reflection in −k at even q; both −k and π−k at odd q | [`unique_uniform_sampling`](HarperSquare/PreprintResults.lean#L1006) — `HarperSquare/PreprintResults.lean:1006` |
| following unnumbered example: (1+ε cos k) dk/(2π), moments, exact odd-q mean, even-q failure at degree one | [`cosine_biased_sampling`](HarperSquare/PreprintResults.lean#L1046) — `HarperSquare/PreprintResults.lean:1046` |
| odd-harmonic vanishing from Corollary 3.4’s paired imaginary Poisson kernel | [`odd_layers`](HarperSquare/MainSteps/OddHarmonics.lean#L128) — `HarperSquare/MainSteps/OddHarmonics.lean:128` |

## Unnumbered identities and semantic conventions

- §1 windows, relative half-window convergence: `window_coarea`, `uniform_window_limit`, `krasovsky_relative_windows`.
- §2 magnetic hops, whole-period Chambers identity, real pushforward density and free-square return series: `Core`, `HarperSquare.prop1_magnetic_commutation`, `prop1_operator_chambers`, `prop1_coarea`, `reference_returns`; the site Neumann identity is in `Supplement`.
- Literal Hilbert-space objects are `Preprint.SquareState`, `hilbertU`, `hilbertV`, `hilbertH`; `hilbert_hops_spec` states all coordinate actions and unitarity. `Preprint.reference_basic_facts` records reference bounds; §3 uses `MainSteps.reference_weighted_endpoint_dominated` for its weighted endpoint limit.
- §3 layer walk and actual Fourier translation: `HarperSquare.prop3_split_step`, `prop3_layer_fourier`; elapsed Hamilton equations and positive-branch sum: `prop7_hamilton_equations`, `prop3_positive_time`. Tick determinant, unitarity, and stopped compressions are also proved in `Clock` and its imported `RowProofs`/`StopProofs` modules.
- §6 axial degree and root multiplicity conventions are explicit in `clearedAxial`, `nodePolynomial`, `NodeCharts`, `axial_degrees`. Area forms are coefficients of actual complex differentials, via `logArea`; the continuation proof is `MeanSteps.root_area_descends`, `phase_area_rational_identity`, and `chart_area_from_rational`; it uses splitting-field symmetry and evaluation of the descended identity.
- §7 poles and stopped states are represented by meromorphic solution **germs**, not by treating a pole’s totalised value as a finite state. `CompleteLevelOrbit.torus_dense` prevents vacuous zero-coordinate orbits; `one_channel_charts` and `channel_boundary_limits` state the channel compactification clauses. The one-site compactification is the concrete two-chart quartic `SquareCurve`.
- §8 `centralW` is the exact multiplier; `inputW` is its linear jet (Proposition 8.1, Step 1) and is not identified with the full multiplier. `regularRow` extends the incident-angle coordinates across the one-channel states.
- §9 the exterior density and endpoint values use actual measures; critical-level totalisations are measure-zero conventions, not pointwise assertions at tips.
- Appendix C is a notation index and has no independently numbered theorem. Its objects are defined in `Core`, `Supplement`, `SiteObjects`, and the `Preprint*` modules. Bibliographical background claims about irrational flux and historical conjectures are not new theorems of this rational-flux preprint.

## File/line map for additional unnumbered identities

These support the numbered statements and definitions; they are not counted as additional theorem-counter blocks.

| Source identity | Lean declaration |
|---|---|
| §1: literal hopping actions, unitarity, magnetic commutation and Harper action | [`hilbert_hops_spec`](HarperSquare/PreprintHilbert.lean#L44) — `HarperSquare/PreprintHilbert.lean:44` |
| §2: actual energy pushforward density | [`prop1_coarea`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L115) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:115` |
| §2 (elliptic-return): binomial return series for M | [`reference_returns`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L689) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:689` |
| §3: Catalan bandwidth integral | [`reference_band_integral`](HarperSquare/EdgeSteps/EnergyPrerequisites.lean#L693) — `HarperSquare/EdgeSteps/EnergyPrerequisites.lean:693` |
| §3: unitarity of W(k) | [`tick_unitary`](HarperSquare/Clock.lean#L54) — `HarperSquare/Clock.lean:54` |
| §3: det W(k)=1 | [`tick_det`](HarperSquare/Clock.lean#L57) — `HarperSquare/Clock.lean:57` |
| §3: W′(0) | [`prop3_tick_derivative`](HarperSquare/Clock.lean#L96) — `HarperSquare/Clock.lean:96` |
| §3: Hblock/4 on both stopped polarizations | [`prop3_compression`](HarperSquare/Clock.lean#L100) — `HarperSquare/Clock.lean:100` |
| §3: the split-step layer Fourier symbol is the tick | [`prop3_split_step`](HarperSquare/Supplement.lean#L147) — `HarperSquare/Supplement.lean:147` |
| §3: actual layer-walk Fourier action | [`prop3_layer_fourier`](HarperSquare/Supplement.lean#L157) — `HarperSquare/Supplement.lean:157` |
| §3: elapsed-time Hamilton equations | [`prop7_hamilton_equations`](HarperSquare/Supplement.lean#L520) — `HarperSquare/Supplement.lean:520` |
| §3: scan is the sum of increasing elapsed slopes | [`prop3_positive_time`](HarperSquare/Supplement.lean#L489) — `HarperSquare/Supplement.lean:489` |
| §1: uniform relative errors on both half-windows | [`krasovsky_relative_windows`](HarperSquare/PreprintResults.lean#L96) — `HarperSquare/PreprintResults.lean:96` |
| §§1,3: M≥1, logarithmic divergence and weighted edge limits | [`reference_basic_facts`](HarperSquare/PreprintSpectral.lean#L273) — `HarperSquare/PreprintSpectral.lean:273` |
| §7: both reflections conjugate elapsed area and time | [`reflection_area_and_velocity`](HarperSquare/PreprintCircuit.lean#L19) — `HarperSquare/PreprintCircuit.lean:19` |
| Appendix A: ordinary-energy resolvent composition | [`site_resolvent_composition`](HarperSquare/PreprintSpectral.lean#L494) — `HarperSquare/PreprintSpectral.lean:494` |

## Notation and conventions

French intervals `]a;b[`, `[a;b]`, `[a;b[` and `]a;b]` mean `Set.Ioo`, `Set.Icc`, `Set.Ico` and `Set.Ioc`, respectively. Integrals over a full turn may use Ioc rather than Ico: their uniform Lebesgue laws agree. Endpoint atoms below are always individual singleton masses, never the mass of the two-tip set.

| Printed notation | Lean object / convention |
|---|---|
| `0 = (0,0)`, `δ₀` | `Preprint.originVector` in the actual Hilbert space; `siteDelta` in the auxiliary amplitude model |
| `⟨A δ₀ ; δ₀⟩`, linear in the first slot | Mathlib uses the opposite slot convention: the SAME scalar is `inner ℂ originVector (A originVector)`. In particular the resolvent statements keep this order; reversing the Lean arguments would conjugate the boundary value. |
| `ν_H` | `harperSiteLaw f` |
| `mathsf v_x(ψ)` | `delta x ψ = sqrt (1-x² sin² ψ)` |
| `c_{d,q}`, `c_{d,∞}` | `taylor (g f) d`, `taylor M d`; difference `centreError f d` |
| `B_{d,ℓ}` | `Preprint.scaledLayerTaylor f ℓ d`; also `4^d * layerTaylor f ℓ d` in the t-coordinate |
| `mathcal G_{g_q}` | Holomorphic witness in `Preprint.cauchy_positive_response`, agreeing with `energyCauchy` and `densityCauchy` in the upper half-plane |
| `mathcal L(E)`, `mathcal L_q(t)` | `eastLyapunov f E`, `lyapunovHeight t`; level independence is `lyapunov_level_identity` |
| Parts `i.`, `ii.`, … | The printed part labels are recorded on each multipart item above. |
