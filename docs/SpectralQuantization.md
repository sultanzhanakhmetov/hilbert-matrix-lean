# Spectral quantization · Correspondence for revision 2

Ranges refer to main.tex of the corresponding paper and include the endpoints. See SpectralQuantization.csv for individual lines. Each reference names a file in proofs/ and the first line of a declaration. The name in parentheses is the local declaration name, which may have a different namespace from the filename. HilbertAlgebraicNonzeroNew is in algebra/ in the supplement to paper 16.

The links are at the level of results and proof blocks. They are not a translation of individual LaTeX lines into Lean tactics. An alternative proof can verify the same conclusion. External supplies an input or interpretation. Scope and Context mark the boundary of the formal claims. Numerical results require the accompanying scripts.

| Lines | Block | What is compared | Lean source |
|---|---|---|---|
| 1–36 | Text | Preamble and author | — |
| 37–55 | Summary | Spectral window and critical transition | `UniformAudit.lean:10 (uniform_quantization)`<br>`Hilbert18TransitionFirstOrder.lean:62 (first_order)` |
| 56–67 | Definition | Index k=i+1 and ordered finite spectrum | `Hilbert18Statement.lean:35 (lambda)`<br>`Hilbert18Statement.lean:38 (lambda_antitone)`<br>`Hilbert18EigenBounds.lean:6 (eigenvalue_bounds)` |
| 68–78 | Definition | Continuous log gamma phase with fixed value at zero | `Hilbert18Statement.lean:13 (gammaPhase)`<br>`Hilbert18Statement.lean:17 (theta)`<br>`Hilbert18Statement.lean:25 (theta_zero)`<br>`Hilbert18GammaBranch.lean:7 (log_im_eq)`<br>`Hilbert18GammaBranch.lean:20 (log_exponential)` |
| 79–93 | Theorem 1.1 | Error constant before the endpoint, uniqueness of the equation alone | `UniformAudit.lean:10 (uniform_quantization)`<br>`Hilbert18PhaseGridNat.lean:8 (phase_grid_eventual)`<br>`Hilbert18EigenQuantization.lean:17 (actual_eigen_quantization)` |
| 94–105 | Corollary in text | Scaling in k and specialization at α=1 | `Hilbert18OrdinaryPhase.lean:11 (ordinary_rule)`<br>`UniformAudit.lean:10 (uniform_quantization)` |
| 106–123 | Context | Counting law, comparison and prior work | — |
| 124–166 | Summary | Determinant normalization and dependence on previous work | `Hilbert18FullUniform.lean:14 (uniform_barnes_all)` |
| 167–178 | Definition | Barnes function on the right half-plane via Hurwitz normalization | `Hilbert18BarnesReal.lean:39 (barnesLog)`<br>`Hilbert18BarnesGDefinition.lean:13 (G_real)`<br>`Hilbert18BarnesGDefinition.lean:18 (G_shift)` |
| 179–190 | Definition | Nonvanishing even part, branches and meromorphic expression | `Hilbert18BarnesComplexCoeff.lean:19 (evenC)`<br>`Hilbert18BarnesImaginary.lean:31 (even_full)`<br>`Hilbert18BarnesImaginary.lean:33 (even_symmetry)`<br>`Hilbert18ArticleBarnes.lean:20 (Cdirect_meromorphic)` |
| 191–198 | Proof | Phase modulo 2π and conjugation | `Hilbert18BarnesConjugation.lean:49 (evenC_positive_above)`<br>`Hilbert18BarnesCriticalMatch.lean:88 (Barnes_phase)` |
| 199–214 | Definition | Subtracted integral, with Lean parameter z=1−d | `Hilbert18BelowComplexCoefficient.lean:8 (Cint)`<br>`Hilbert18BelowComplexKernel.lean:12 (W0)`<br>`Hilbert18BelowComplexMatch.lean:50 (J_real)` |
| 215–219 | Lemma 2.1 | Open strip 0<Re d<2, equivalently abs(Re z)<1 | `Hilbert18BelowComplexCoefficient.lean:81 (Cint_identity)` |
| 220–232 | Proof | Kernel expansion and moment cancellations | `Hilbert18BarnesKernel.lean:43 (F_identity)`<br>`Hilbert18BarnesTerms.lean:27 (F_terms)`<br>`Hilbert18BarnesTerms.lean:21 (coefficients_cancel)`<br>`Hilbert18BarnesTerms.lean:24 (moments_cancel)` |
| 233–244 | Proof | Mellin transform, subtraction and continuation | `Hilbert18BarnesMellin.lean:32 (F_mellin)`<br>`Hilbert18BarnesContinuation.lean:111 (M_eq_E)`<br>`Hilbert18BarnesLogProduct.lean:37 (integral_log_product)` |
| 245–263 | Proof | Product reduction and analytic identity | `Hilbert18BarnesAlgebra.lean:54 (closed_log_product)`<br>`Hilbert18BarnesActualC.lean:26 (C_closed)`<br>`Hilbert18BelowComplexCoefficient.lean:21 (Cint_analytic)` |
| 264–274 | Definition | Corrected kernel, branch, unregularized and regularized coefficients | `Hilbert18BarnesBridge.lean:9 (Ewide)`<br>`Hilbert18BarnesBridge.lean:10 (Cwide)`<br>`Hilbert18BarnesComplexCoeff.lean:20 (CregB)` |
| 275–281 | Lemma 2.2 | Equality after multiplying by d on −1<Re d<1 | `FullStrip.lean:40 (whole_identity)` |
| 282–296 | Proof | Positive real line calculation and Frullani cross term | `HilbertBelowLinearU.lean:58 (regularized_u)`<br>`HilbertBelowScalarIntegrals.lean:45 (Ju_identity)`<br>`HilbertBelowConstantSplit.lean:49 (Q_split)`<br>`Hilbert18BarnesBridge.lean:26 (Cwide_real)` |
| 297–311 | Proof | The original narrow strip is only an intermediate step. Γ(2+2d) removes the remaining apparent pole | `Hilbert18BarnesBridge.lean:38 (Ewide_analytic)`<br>`FullStrip.lean:13 (whole_analytic)`<br>`FullStrip.lean:30 (agree)`<br>`FullStrip.lean:40 (whole_identity)` |
| 312–334 | Summary | Closed frequency interval and weight at the moving edge | `Hilbert18UniformWave.lean:15 (waveScale)`<br>`Hilbert18FullUniform.lean:11 (barnesLeading)` |
| 335–340 | Theorem 3.1 | Both waves, joint value at zero and weighted error | `Hilbert18FullUniform.lean:14 (uniform_barnes_all)`<br>`Hilbert18BarnesEndpoint.lean:9 (pole_joint_limit)`<br>`Hilbert18BarnesEndpoint.lean:59 (half_joint_limit)` |
| 341–349 | Theorem 3.1 | Fixed β<1 in both ranges, including −1 | `Hilbert18BarnesBelow.lean:9 (below_closed)`<br>`Hilbert18BarnesImaginary.lean:26 (exact_below)`<br>`PaperEndpoints.lean:21 (negative_branch)`<br>`Hilbert18AllBetaBelow.lean:9 (lambda_minus)` |
| 350–372 | Proof | Removal of the two zeros uniformly through zero frequency | `Hilbert18UniformSymbol.lean:81 (hY_uniform_bounds)`<br>`Hilbert18UniformFlat.lean:50 (flat_joint_smoothAt)` |
| 373–392 | Alternative | Wilson integral used in print. Formal development proves specialized moments | `DualHahnOrthogonality.lean:152 (orthogonality)`<br>`HilbertWilsonMass.lean:353 (weighted_basis_moment)` |
| 393–413 | Proof | Dual Hahn polynomials, spectral measure and recurrence | `DualHahnCore.lean:182 (q_terminating)`<br>`HilbertWaveDensity.lean:29 (density_B)`<br>`DualHahnGram.lean:126 (jacobi_q)` |
| 414–443 | Proof | Completeness, Hilbert action, spectrum bounds | `DualHahnHilbertBasis.lean:52 (hilbertBasis)`<br>`HilbertWilsonMass.lean:424 (first_row)`<br>`Hilbert18EigenBounds.lean:6 (eigenvalue_bounds)` |
| 444–465 | Proof | Green entries, generating series and Darboux limit | `GreenTraceShift.lean:66 (greenOp_single)`<br>`HilbertQGeneratingGlobal.lean:39 (q_generating_global)`<br>`HilbertDarbouxBoundary.lean:67 (centered_darboux)` |
| 466–489 | Lemma 3.2 | Rank-one determinant and residual, including a=0 | `Hilbert18UniformDeterminant.lean:33 (det_exact)`<br>`HilbertResidualSpectral.lean:93 (actual_residual_tail)`<br>`HilbertCriticalResidual.lean:19 (actual_residual_tail_crit)` |
| 490–513 | Definition | Origin values and logarithmic counterterm | `HilbertStatement.lean:28 (v)`<br>`Hilbert18UniformPositiveRate.lean:15 (logConstant)` |
| 514–530 | Proof | Fourier transform for a>0 and a=0 | `FourierPair.lean:199 (inverse_fourier_v)`<br>`HilbertCriticalFourier.lean:87 (inverse_fourier_v_zero)` |
| 531–540 | Theorem 3.3 | Pointwise normalization, including the endpoint | `Hilbert18UniformPositiveRate.lean:22 (positive_limit_nonneg)` |
| 541–547 | Scope | Generalization in prose. Formal results cover the specific symbols used | `HilbertBelowLogLimit.lean:21 (logdet_below)`<br>`Hilbert18MinusLogLimit.lean:22 (logdet_below)` |
| 548–557 | Lemma 3.4 | Nuclear difference and trace identity for C³ data | `GreenSmoothFunctional.lean:96 (smoothDiff_op)`<br>`GreenTraceLemma.lean:40 (trace_integral_real)`<br>`GreenTraceLemma.lean:60 (finite_trace_shift)` |
| 558–587 | Proof | Green expansion and logarithm test | `GreenTraceShift.lean:37 (diffSeries)`<br>`HilbertFiniteCharacteristic.lean:173 (green_characteristic)`<br>`GreenLogTraceShift.lean:27 (logarithmic_trace_shift)` |
| 588–602 | Alternative | Formal proof uses a Chebyshev expansion | `GreenSmoothFunctional.lean:49 (U_expansion)`<br>`GreenSmoothTrace.lean:108 (smooth_trace_integral)` |
| 603–657 | Proof | Reference recurrence, Abel extraction and linear trace | `ReferenceMomentRecurrence.lean:64 (moment_unique)`<br>`ReferenceAbelNormalized.lean:75 (abel_linear_constant)`<br>`ReferenceLinearTrace.lean:92 (linear_trace)` |
| 658–711 | Proof | Nonlinear trace limit for the two half-lines | `LogEmbeddingOffDiagonal.lean:66 (offdiagonal_L2)`<br>`LogEmbeddingLimitConjugation.lean:65 (cross_trace_linear)`<br>`LogEmbeddingNonlinearLimit.lean:65 (nonlinear_limit)` |
| 712–726 | Lemma 3.5 | Five derivative bounds independent of the symbol parameter | `HilbertWaveLemma.lean:15 (wave_lemma)` |
| 727–791 | Proof | Transfer defects, products and normalization | `HilbertRealResidual.lean:68 (divResidual_bound)`<br>`HilbertGrowingFrequency.lean:64 (growing_products)`<br>`HilbertOscillatingWaves.lean:12 (growing_waves)`<br>`HilbertDarbouxBoundary.lean:67 (centered_darboux)` |
| 792–819 | Proof | Kernel derivatives with uniform control | `Hilbert18UniformKernel.lean:77 (plus_deriv_decay_uniform)`<br>`Hilbert18UniformContour.lean:48 (top_subtracted_uniform)` |
| 820–827 | Lemma 3.6 | Conjugated operator and distinguished column | `Hilbert18UniformTail1.lean:95 (tail_lemma_uniform)` |
| 828–858 | Proof | Green kernel and cutoffs. Only the decay orders needed in the proof are used formally | `HilbertGreenTailOps.lean:20 (green_tail_ops)`<br>`Hilbert18UniformOmitted1.lean:94 (omitted_tail_ops_uniform)` |
| 859–904 | Proof | Reflected contribution, residue and Schur bounds | `Hilbert18UniformReflectedFourier.lean:62 (reflected_phase_fourier_uniform)`<br>`Hilbert18UniformRetained.lean:90 (retained_residual_bound_uniform)`<br>`HilbertTailColumns.lean:16 (column_bound)` |
| 905–921 | Lemma 3.7 | Common cutoff for the forward and inverse estimates. Squared weight dominates the first power | `Hilbert18UniformForwardInverse.lean:52 (forward_square_threshold_uniform)`<br>`Hilbert18UniformLemma51.lean:31 (inverse_square_lemma_threshold_uniform)` |
| 922–969 | Proof | Midpoint approximation and common exponential bounds | `Hilbert18UniformForwardInverse.lean:18 (common_plus_bounds_uniform)`<br>`Hilbert18UniformExpInverse.lean:91 (exp_inverse_bound_uniform)`<br>`Hilbert18UniformRegularity.lean:37 (regularity_frequency_uniform)` |
| 970–1005 | Proof | Schur complement, shifted sampling and second order | `HilbertActualTailPivot.lean:26 (actual_pivot)`<br>`Hilbert18UniformPivotColumn.lean:10 (shifted_column_uniform)`<br>`Hilbert18UniformPivotRatio.lean:29 (actual_ratio_uniform)`<br>`Hilbert18UniformPivotSecond.lean:34 (second_order_uniform)` |
| 1006–1019 | Proof | Pointwise constant and uniform telescoping | `Hilbert18UniformTelescope.lean:9 (telescoping_uniform)`<br>`Hilbert18UniformPositiveRate.lean:131 (positive_rate_uniform)` |
| 1020–1061 | Proof | Second weight, commutators and inverse vector | `Hilbert18UniformSquareTail.lean:29 (square_tail_lemma_uniform)`<br>`Hilbert18UniformSquareInverse.lean:64 (actual_square_inverse_uniform)`<br>`Hilbert18UniformSpectralInput.lean:12 (spectral_square_inverse_input_uniform)` |
| 1062–1068 | Lemma 3.8 | Moving evaluation, representative of the inverse, and joint endpoint | `Hilbert18UniformEvaluationStrong.lean:14 (spectral_evaluation_uniform_strong)`<br>`Hilbert18UniformResidual.lean:72 (pointwise_residual_uniform)`<br>`Hilbert18UniformDeterminant.lean:19 (leading_eq)` |
| 1069–1105 | Proof | Real wave controls the pole and the weighted error | `Hilbert18UniformWaveAll.lean:79 (wave_error_uniform)`<br>`Hilbert18UniformEvalBound.lean:36 (eval_weighted_uniform)`<br>`Hilbert18UniformEvalError.lean:13 (wave_sample_error_uniform)` |
| 1106–1124 | Proof | One-sided transform and scalar identity | `HilbertWienerHopfInverse.lean:17 (halfline_inverse)`<br>`HilbertCriticalWienerHopf.lean:15 (halfline_inverse_crit)`<br>`Hilbert18UniformDeterminant.lean:19 (leading_eq)` |
| 1125–1147 | Proof | Reconstruction and identification of the phase | `Hilbert18UniformDeterminant.lean:46 (det_uniform_normalized)`<br>`Hilbert18BarnesImaginary.lean:14 (exact_above)`<br>`Hilbert18BarnesCriticalMatch.lean:88 (Barnes_phase)`<br>`Hilbert18PhaseGammaRatio.lean:72 (integral_phase_exponential)` |
| 1148–1159 | Alternative | Cosine normalization. Lean uses the scaled determinant directly for root counting | `Hilbert18CosineUniform.lean:50 (scaled_cos_uniform)` |
| 1160–1176 | Proof | Positive symbols in both fixed subcritical ranges | `Hilbert18BelowComplexCoefficient.lean:112 (exact_minus)`<br>`Hilbert18BarnesBelow.lean:9 (below_closed)`<br>`PaperEndpoints.lean:21 (negative_branch)` |
| 1177–1193 | Definition | Critical data, positivity and linear term of the regularized coefficient | `Hilbert18CriticalData.lean:12 (ell)`<br>`Hilbert18CriticalData.lean:14 (K)`<br>`Hilbert18ArticleBarnes.lean:49 (K_positive)`<br>`Hilbert18ArticleBarnes.lean:34 (pole_expansion)`<br>`Hilbert18ArticleBarnes.lean:42 (half_expansion)` |
| 1194–1207 | Proof | Joint limit and agreement with the half-size normalization | `Hilbert18CriticalData.lean:54 (critical_relative)`<br>`PaperEndpoints.lean:13 (half_constant)` |
| 1208–1211 | External | GP supplies the Haar interpretation | — |
| 1212–1229 | Corollary 4.1 | First correction and effective shift, uniformly on [0,X] | `Hilbert18TransitionFirstOrder.lean:62 (first_order)`<br>`Hilbert18TransitionEffective.lean:28 (effective_bound)` |
| 1230–1240 | Proof | Scaled exponential and Taylor remainder | `Hilbert18TransitionUnscaled.lean:23 (unscaled_error)`<br>`Hilbert18TransitionTaylor.lean:35 (f_taylor)` |
| 1241–1255 | Proof | Phase monotonicity and uniqueness on larger intervals | `Hilbert18PhaseRoots.lean:38 (phase_strict_mono)`<br>`Hilbert18PhaseGridNat.lean:8 (phase_grid_eventual)`<br>`UniformAudit.lean:10 (uniform_quantization)` |
| 1256–1265 | Lemma 5.1 | One index per closed phase interval and no additional indices through mπ | `PaperEndpoints.lean:37 (phase_intervals)`<br>`Hilbert18GridIndex.lean:9 (grid_index)`<br>`Hilbert18FrequencyZeros.lean:20 (U_zero_iff_freq)` |
| 1266–1281 | Proof | Artificial zero at the origin, positive determinant at threshold | `Hilbert18RootCountProduct.lean:13 (det_one_pos)`<br>`Hilbert18CosineUniform.lean:50 (scaled_cos_uniform)` |
| 1282–1293 | Proof | Existence and localization | `Hilbert18RootExistence.lean:44 (existence_eventual)`<br>`Hilbert18CosineRootControl.lean:32 (thin_root_eventual)` |
| 1294–1316 | Proof | Exact product and probe bounds | `Hilbert18RootCountProduct.lean:25 (U_product)`<br>`Hilbert18ProbeControl.lean:35 (probe_uniform)`<br>`Hilbert18ProbeUpper.lean:20 (probe_numeric)` |
| 1317–1335 | Proof | 13/10 per selected factor against total at most 8/5 | `Hilbert18SelectedRatio.lean:31 (scaledRatio_lower)`<br>`Hilbert18LocalCount.lean:60 (local_count)`<br>`Hilbert18GridCount.lean:12 (grid_count)` |
| 1336–1345 | Proof | Simplicity, order and eigenvalue error | `Hilbert18GridSimplicity.lean:17 (simple_eigenvalue_eventual)`<br>`UniformAudit.lean:10 (uniform_quantization)` |
| 1346–1353 | Derived | Fixed index and moving index with positive limiting ratio. Lean uses k(n)+1 for the one-based index | `Hilbert18FixedRootLimit.lean:14 (fixed_root_limit)`<br>`Verified18.lean:25 (moving_limit)` |
| 1354–1372 | Corollary 6.1 | Zero-based internal index, ρ, signs and sixth-order error | `Hilbert18InverseFreq.lean:10 (freq_expansion)`<br>`Hilbert18EigenExpansion.lean:13 (eigen_expansion)`<br>`Hilbert18EigenExpansion.lean:52 (rho_formula)` |
| 1373–1389 | Proof | Positive sign before ηa³ in the Taylor polynomial | `Hilbert18PhaseEta.lean:48 (explicit_quintic)`<br>`Hilbert18EigenExpansion.lean:47 (ordinary_eta)`<br>`Hilbert18EigenExpansion.lean:42 (ordinary_ell)` |
| 1390–1405 | Proof | Spectral norm, strict inequality and best approximation over real matrices | `Hilbert18RelativeRankFinal.lean:42 (relative_rank_exact)`<br>`Hilbert18RankFrequency.lean:11 (numerical_rank_frequency)` |
| 1406–1417 | Definition | Proxy for the first frequency and phase score | `Hilbert18FirstProxy.lean:17 (proxy_eventual)`<br>`Hilbert18RankPhaseApprox.lean:10 (Xi)` |
| 1418–1432 | Theorem 7.1 | Bounds with floors and logarithmic growth | `Hilbert18RankBracket.lean:27 (rank_bracket)`<br>`Hilbert18RankRounding.lean:69 (stable_floor)`<br>`Hilbert18RankGrowth.lean:9 (rank_growth)` |
| 1433–1461 | Proof | First-root error propagated to the threshold | `Hilbert18ThresholdLipschitz.lean:52 (g_quadratic_lipschitz)`<br>`Hilbert18RankPhaseApprox.lean:12 (threshold_approx)`<br>`Hilbert18XiGrowth.lean:9 (xi_growth)` |
| 1462–1468 | Corollary 7.2 | Actual failures, counted up to integer X | `Hilbert18ActualExceptions.lean:16 (actual_exception_log_bound)` |
| 1469–1492 | Alternative | Finite increments give separation in the formal proof | `Hilbert18XiIncrement.lean:10 (xi_increment)`<br>`Hilbert18ExceptionSeparation.lean:9 (xi_separation)`<br>`Hilbert18RankGrowth.lean:42 (failure_near)` |
| 1493–1520 | Context | Comparison with the external Beckermann–Townsend bound | — |
| 1521–1633 | Numerical | Finite comparisons, independent of the proof. See anc/ | — |
| 1634 | Text | Disclosure and references | — |
| 1635–1681 | Documentation | Formal verification, selected modules and limitations | `Verified18.lean:1` |
| 1682–1733 | Text | Disclosure, literature and end matter | — |
