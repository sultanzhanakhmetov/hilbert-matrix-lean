# Hilbert determinants · Correspondence for revision 2

Ranges refer to main.tex of the corresponding paper and include the endpoints. See HilbertDeterminants.csv for individual lines. Each reference names a file in proofs/ and the first line of a declaration. The name in parentheses is the local declaration name, which may have a different namespace from the filename. HilbertAlgebraicNonzeroNew is in algebra/ in the supplement to paper 16.

The links are at the level of results and proof blocks. They are not a translation of individual LaTeX lines into Lean tactics. An alternative proof can verify the same conclusion. External supplies an input or interpretation. Scope and Context mark the boundary of the formal claims. Numerical results require the accompanying scripts.

| Lines | Block | What is compared | Lean source |
|---|---|---|---|
| 1–35 | Text | Preamble and author | — |
| 36–53 | Summary | Fixed frequency, critical scaling and probabilistic application | `HilbertTheorem11.lean:5 (theorem11)`<br>`HilbertCriticalGeneralMain.lean:15 (general_critical)`<br>`HilbertProbabilityAsymptotic.lean:10 (parity_asymptotic)` |
| 54–65 | Definition | Matrix, index origin and normalization | `HilbertStatement.lean:67 (hilbert)`<br>`HilbertStatement.lean:70 (detHilbert)` |
| 66–75 | Theorem 1.1 | Positive amplitude and additive error with fixed parameters | `HilbertStatement.lean:74 (Theorem11)`<br>`HilbertTheorem11.lean:5 (theorem11)` |
| 76–88 | Theorem 1.1 | Uncentered correction with the negative sine term | `HilbertUncenteredCorrection.lean:8 (correction)` |
| 89–97 | Definition | Even transform with separate origin value | `HilbertStatement.lean:21 (frequency)`<br>`HilbertStatement.lean:24 (exponent)`<br>`HilbertStatement.lean:26 (v0)`<br>`HilbertStatement.lean:28 (v)` |
| 98–104 | Definition | Counterterm, shift and quadratic functional | `HilbertStatement.lean:34 (Qv)`<br>`HilbertStatement.lean:37 (J)`<br>`HilbertStatement.lean:40 (Lstar)` |
| 105–110 | Proof | Local regularity and integrability | `FourierPair.lean:118 (v_continuous_zero)`<br>`FourierPair.lean:102 (v_integrable)` |
| 111–124 | Definition | Reference amplitude and phase, gamma ratio, principal representative modulo 2π | `HilbertStatement.lean:49 (Aref)`<br>`HilbertStatement.lean:53 (thetaRef)`<br>`HilbertStatement.lean:57 (complexAmplitude)`<br>`HilbertStatement.lean:65 (theta)` |
| 125–166 | Context | Prior work, scope and comparison of regimes | — |
| 167–178 | Definition | Removal of the spectral zero and positivity | `PositiveHilbertFactor.lean:122 (hY)`<br>`ReferenceSymbolAnalytic.lean:59 (HY)` |
| 179–195 | Proof | Terminating polynomials, density and completeness | `DualHahnCore.lean:182 (q_terminating)`<br>`HilbertWaveDensity.lean:29 (density_B)`<br>`DualHahnOrthogonality.lean:152 (orthogonality)`<br>`DualHahnHilbertBasis.lean:52 (hilbertBasis)` |
| 196–212 | Proof | Three-term recurrence and Green entries | `DualHahnGram.lean:126 (jacobi_q)`<br>`GreenTraceShift.lean:66 (greenOp_single)` |
| 213–226 | Proof | Generating series and fixed-frequency waves | `HilbertQGeneratingGlobal.lean:39 (q_generating_global)`<br>`HilbertDarbouxBoundary.lean:67 (centered_darboux)` |
| 227–236 | Lemma 2.1 | Finite projection and residual in tail coordinates | `ProjectedHilbertFactor.lean:205 (factorization_first)`<br>`HilbertResidualSpectral.lean:93 (actual_residual_tail)` |
| 237–248 | Proof | Polynomial change of basis, triangular quotient and inverse compression | `ProjectedHilbertFactor.lean:205 (factorization_first)`<br>`HilbertResidualSpectral.lean:93 (actual_residual_tail)` |
| 249–265 | Proof | Fourier pair, with the inverse convention in the text | `FourierPair.lean:159 (fourier_v)`<br>`FourierPair.lean:199 (inverse_fourier_v)` |
| 266–275 | Theorem 3.1 | Pointwise logarithmic determinant, then stronger centered estimate | `PositiveDeterminantAsymptotic.lean:62 (positive_logdet_limit)`<br>`HilbertPositiveRate.lean:10 (positive_rate)` |
| 276–285 | Lemma 3.2 | C³ symbol, zero at zero, nuclear difference and exact trace | `GreenSmoothFunctional.lean:96 (smoothDiff_op)`<br>`GreenTraceLemma.lean:40 (trace_integral_real)`<br>`GreenTraceLemma.lean:60 (finite_trace_shift)` |
| 286–294 | Proof | Rank-one Green expansion and finite compression | `GreenTraceShift.lean:37 (diffSeries)`<br>`GreenFiniteTrace.lean:66 (finite_power_trace)` |
| 295–315 | Proof | Logarithmic test and characteristic determinant | `HilbertFiniteCharacteristic.lean:173 (green_characteristic)`<br>`GreenLogTraceShift.lean:27 (logarithmic_trace_shift)` |
| 316–330 | Alternative | Formal proof uses a Chebyshev expansion for the smooth extension | `GreenSmoothFunctional.lean:49 (U_expansion)`<br>`GreenSmoothTrace.lean:108 (smooth_trace_integral)` |
| 331–346 | Proof | Reference projection and recurrence | `ReferenceDiagonal.lean:39 (reference_diagonal)`<br>`ReferenceMomentRecurrence.lean:64 (moment_unique)` |
| 347–367 | Proof | Even generating series and subtraction at the origin | `ReferenceEvenKernel.lean:49 (even_series)`<br>`ReferenceAbelNormalized.lean:75 (abel_linear_constant)` |
| 368–385 | Alternative | Removal of smoothing and linear trace | `ReferenceUnsmoothing.lean:142 (reference_trace)`<br>`ReferenceLinearTrace.lean:92 (linear_trace)` |
| 386–409 | Proof | Logarithmic embedding and opposite half-lines | `LogEmbeddingOffDiagonal.lean:66 (offdiagonal_L2)`<br>`LogEmbeddingSmoothHS.lean:54 (comm_smooth_HSConv)` |
| 410–440 | Proof | Finite derivative and limiting trace | `LogEmbeddingNonlinearLimit.lean:65 (nonlinear_limit)`<br>`LogEmbeddingLimitConjugation.lean:65 (cross_trace_linear)` |
| 441–449 | Definition | Centered variable and lower edge | `HilbertTailFinal.lean:10 (anchor)`<br>`HilbertWaveLemma.lean:8 (X)` |
| 450–459 | Lemma 4.1 | Five frequency derivatives, symmetry and both branches. X_j ≥ n for j ≥ n | `HilbertWaveLemma.lean:15 (wave_lemma)` |
| 460–483 | Proof | Taylor defects and difference quotients | `HilbertTransfer.lean:409 (wave_taylor_remainders)`<br>`HilbertRealResidual.lean:68 (divResidual_bound)` |
| 484–513 | Proof | Inverse steps and growing window | `HilbertInverseBasisBound.lean:77 (invEntry_bound)`<br>`HilbertGrowingFrequency.lean:64 (growing_products)` |
| 514–524 | Proof | Limit solutions and identification of coefficients | `HilbertOscillatingWaves.lean:12 (growing_waves)`<br>`HilbertWaveMatch.lean:11 (wave_match_of_darboux)` |
| 525–538 | Definition | Reciprocal kernel and its half-line derivatives | `HilbertKernelFourier.lean:60 (FT_kW)`<br>`HilbertKernelRegularity.lean:90 (plus_deriv_decay)` |
| 539–547 | Definition | Translated tail and conjugated error matrix | `HilbertTailFinal.lean:16 (Eentry)`<br>`HilbertActualTailOperator.lean:39 (Eentry_sample)` |
| 548–556 | Lemma 4.2 | Ordinary and weighted norms, diagonal and first column | `HilbertTailFinal.lean:51 (tail_lemma)` |
| 557–564 | Proof | Green kernel contribution | `HilbertTailFinal.lean:21 (green_leading)`<br>`HilbertGreenTailOps.lean:20 (green_tail_ops)` |
| 565–584 | Proof | Discarded high frequencies. Formal estimates use the finite decay orders needed here | `HilbertOmittedTailOps.lean:45 (omitted_tail_ops)` |
| 585–603 | Proof | Direct and reflected terms with error factors | `HilbertWaveEntryPointwise.lean:48 (pointwise_expansion)`<br>`HilbertActualWaveError.lean:60 (actual_errors)` |
| 604–614 | Proof | Contour and weighted decay | `HilbertReflectedGammaRegular.lean:118 (regular_half_zero)`<br>`HilbertReflectedTailPhase.lean:39 (reflected_phase_fourier)` |
| 615–630 | Proof | Schur estimate and column | `HilbertTailSchurEstimate.lean:56 (tail_ops)`<br>`HilbertTailColumns.lean:16 (column_bound)` |
| 631–647 | Lemma 5.1 | Uniform cutoff for forward and inverse estimates | `HilbertForwardThreshold.lean:7 (forward_threshold)`<br>`HilbertLemma51Threshold.lean:13 (inverse_lemma_threshold)` |
| 648–662 | Proof | Midpoint error and scalar pairing | `HilbertActualQuadrature.lean:68 (forward_quadrature)`<br>`HilbertPivotPairing.lean:14 (actual_pairing)` |
| 663–692 | Proof | Weighted inverse, regular representative | `HilbertActualInverseWeight.lean:88 (actual_weighted_inverse)`<br>`HilbertInverseRegularityUniform.lean:8 (regularity_uniform)` |
| 693–714 | Proof | Two Schur complements and shifted column | `HilbertActualTailPivot.lean:26 (actual_pivot)`<br>`HilbertPivotColumn.lean:28 (shifted_column)`<br>`HilbertPivotRatio.lean:14 (actual_ratio)` |
| 715–729 | Proof | Derivative pairing and logarithmic cancellation | `HilbertPivotDerivativePair.lean:11 (derivative_identity)`<br>`HilbertPivotLogStep.lean:11 (log_step)` |
| 730–737 | Proof | Summation and normalization | `HilbertPositiveLogRate.lean:12 (positive_log_rate)`<br>`HilbertPositiveRate.lean:10 (positive_rate)` |
| 738–765 | Proof | Pointwise reconstruction and quadrature at fixed frequency | `HilbertSpectralInverseInput.lean:12 (spectral_inverse_input)`<br>`HilbertPointwiseResidual.lean:10 (pointwise_residual)`<br>`HilbertSpectralEvaluation.lean:11 (spectral_evaluation)` |
| 766–782 | Proof | One-sided inversion and transform | `HilbertWienerHopfInverse.lean:17 (halfline_inverse)`<br>`HilbertExplicitEvaluation.lean:15 (explicit_evaluation)` |
| 783–796 | Proof | Complex amplitude and conversion to a cosine | `HilbertRawMain.lean:13 (raw_main)`<br>`HilbertAmplitudeEquality.lean:34 (amplitude_eq)`<br>`HilbertTheorem11.lean:5 (theorem11)` |
| 797–819 | Definition | Continuation and cancellation at β=0. Lean uses d as argument | `HilbertContinuationFinal.lean:29 (meromorphic)`<br>`HilbertContinuationFinal.lean:40 (below)`<br>`HilbertBelowZero.lean:14 (coefficient_half)` |
| 820–828 | Theorem 6.1 | Fixed −1<β<1, dominant equivalent only | `HilbertBelowTheorem6.lean:47 (below_threshold)` |
| 829–842 | Proof | Positive determinant with the modified kernel | `HilbertBelowFourierPair.lean:47 (inverse_fourier_w)`<br>`HilbertBelowMain.lean:31 (below_main_n)` |
| 843–878 | Proof | Linear integral, quadratic and gamma factors | `HilbertBelowLinearU.lean:58 (regularized_u)`<br>`HilbertBelowConstantSplit.lean:49 (Q_split)`<br>`HilbertBelowScalarIntegrals.lean:45 (Ju_identity)`<br>`HilbertBelowCoefficient.lean:60 (C_eq_explicit)` |
| 879–884 | Context | No uniform continuation of the remainder | — |
| 885–898 | Definition | Zero-frequency kernel and threshold factors | `HilbertCriticalConstants.lean:15 (Tcrit)`<br>`HilbertCriticalFourier.lean:47 (fourier_v_zero)` |
| 899–911 | Theorem 7.1 | Separate half and general shifts, including relative remainders | `HilbertCriticalHalfMain.lean:15 (half_critical)`<br>`HilbertCriticalGeneralMain.lean:15 (general_critical)`<br>`HilbertCriticalRelative.lean:42 (half_critical_relative)`<br>`HilbertCriticalRelative.lean:13 (general_critical_relative)` |
| 912–931 | Proof | Threshold positive factor | `HilbertCriticalResidual.lean:19 (actual_residual_tail_crit)`<br>`HilbertCriticalPositiveRate.lean:163 (positive_rate_crit)` |
| 932–970 | Proof | Squared weight and uniform control of the inverse | `HilbertCriticalSquareInverse.lean:79 (actual_square_inverse_crit)`<br>`HilbertCriticalSquareSpectralInput.lean:9 (spectral_square_inverse_input_crit)` |
| 971–994 | Proof | Coalescing waves and endpoint evaluation | `HilbertCriticalHalfWave.lean:48 (half_wave_zero)`<br>`HilbertCriticalGeneralWave.lean:15 (general_wave_zero)` |
| 995–1001 | Proof | Pointwise sum at zero | `HilbertCriticalHalfSeries.lean:42 (pointwise_half_residual)`<br>`HilbertCriticalGeneralSeries.lean:52 (pointwise_general_residual)` |
| 1002–1034 | Proof | Two moments and critical asymptotics | `HilbertCriticalHalfEvaluation.lean:12 (spectral_evaluation_half)`<br>`HilbertCriticalGeneralEvaluation.lean:14 (spectral_evaluation_general)`<br>`HilbertCriticalFirstMoment.lean:26 (Z1_ratio)` |
| 1035–1039 | Proof | Singularity type of the coefficient | `HilbertContinuationFinal.lean:58 (pole_positive)`<br>`HilbertContinuationFinal.lean:51 (removable_at_half)` |
| 1040–1057 | External | GP supplies the Haar interpretation. The deterministic limit uses half-size n | `HilbertCriticalHalfMain.lean:15 (half_critical)` |
| 1058–1064 | Corollary 7.2 | Closed expression with the real part of the zeta derivative | `HilbertClosedConstantC0.lean:14 (C0_closed)` |
| 1065–1085 | Proof | Regularized Mellin derivative | `HilbertClosedConstantIntegral.lean:48 (C0_log)`<br>`HilbertClosedConstantMellinAnalytic.lean:55 (normalized_deriv)` |
| 1086–1110 | Proof | Mellin series and Hurwitz values | `HilbertClosedConstantMellinTerms.lean:75 (ff_integral)`<br>`HilbertClosedConstantFinal.lean:62 (C0_log_closed)` |
| 1111–1132 | External | FTZ input and probabilistic normalization. Lean starts at the displayed integral | `HilbertGapConstantFinal.lean:9 (logGap)` |
| 1133–1147 | Proof | Mellin identity and derivative | `HilbertGapMellinIdentity.lean:91 (GM_eq)`<br>`HilbertGapMellinExtension.lean:74 (GM_eq_extended)`<br>`HilbertGapConstantFinal.lean:55 (gap_derivative_value)` |
| 1148–1163 | Proof | Closed gap constant and ratio | `HilbertGapConstantFinal.lean:89 (Cgap_closed)`<br>`HilbertGapConstantFinal.lean:102 (ratio_closed)` |
| 1164–1182 | Corollary 8.1 | Signs and the weighted pair of squares | `HilbertSignBeta.lean:4 (sign_beta)`<br>`HilbertPairSquares.lean:63 (pair_main)` |
| 1183–1194 | Corollary 8.2 | Conditional on even support and the finite transform identity | `HilbertProbabilityAsymptotic.lean:10 (parity_asymptotic)`<br>`HilbertProbabilityParity.lean:43 (probability_switch)` |
| 1195–1206 | External | GP and conjugate pairing supply the two inputs | `HilbertProbabilityParity.lean:23 (parity_difference)` |
| 1207–1214 | Corollary 8.3 | Near-zero count. Algebraic nonvanishing uses the separate project | `HilbertNearZeroCorollary.lean:7 (near_zero_count)`<br>`HilbertAlgebraicNonzeroNew.lean:77 (det_nonzero)` |
| 1215–1224 | Proof | Dyadic estimate and the nonzero determinant polynomial | `HilbertNearZeroCount.lean:11 (count_large)`<br>`HilbertAlgebraicNonzero.lean:47 (det_nonzero_of_transcendental_pi)`<br>`HilbertAlgebraicNonzeroNew.lean:73 (pi_transcendental_rat)` |
| 1225–1233 | Context | Example and open question | — |
| 1234–1291 | Numerical | Determinants, pivot tests, integrals and reported digits. See anc/ | — |
| 1292 | Text | Disclosure, literature and end matter | — |
| 1293–1342 | Documentation | Formal verification, selected modules and limitations | `Verified16.lean:1` |
| 1343–1392 | Text | Disclosure, literature and end matter | — |
