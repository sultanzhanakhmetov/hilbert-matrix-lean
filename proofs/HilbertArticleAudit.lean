import HilbertTheorem11
import HilbertUncenteredCorrection
import HilbertBelowTheorem6
import HilbertContinuationFinal
import HilbertCriticalHalfMain
import HilbertCriticalGeneralMain
import HilbertClosedConstantC0
import HilbertGapConstantFinal
import HilbertSignBeta
import HilbertPairSquares
import HilbertNearZeroCorollary
import HilbertProbabilityAsymptotic
import HilbertAlgebraicNonzero
import ProjectedHilbertFactor
import HilbertPositiveRate
import GreenLogTraceShift

/-! Main results of Hexagon 2612.09139v1, gathered into a single audit.
The probability results explicitly take the cited generating function as input;
the gap constant is the integral in the cited FTZ formula.
Algebraic nonvanishing on this 4.24 pin is conditional on transcendence of π;
the accompanying separate new-pin file proves it unconditionally. -/

#print axioms ProjectedHilbertFactor.factorization_first
#print axioms GreenLogTraceShift.logarithmic_trace_shift
#print axioms HilbertPositiveRate.positive_rate
#print axioms HilbertTheorem11.theorem11
#print axioms HilbertUncenteredCorrection.correction
#print axioms HilbertBelowTheorem6.below_threshold
#print axioms HilbertContinuationFinal.meromorphic
#print axioms HilbertContinuationFinal.above
#print axioms HilbertContinuationFinal.below
#print axioms HilbertContinuationFinal.pole_positive
#print axioms HilbertContinuationFinal.removable_at_half
#print axioms HilbertCriticalHalfMain.half_critical
#print axioms HilbertCriticalGeneralMain.general_critical
#print axioms HilbertClosedConstantC0.C0_closed
#print axioms HilbertGapConstantFinal.Cgap_closed
#print axioms HilbertGapConstantFinal.ratio_closed
#print axioms HilbertSignBeta.sign_beta
#print axioms HilbertPairSquares.pair_main
#print axioms HilbertNearZeroCorollary.near_zero_count
#print axioms HilbertProbabilityAsymptotic.parity_asymptotic
#print axioms HilbertProbabilityParity.probability_switch
#print axioms HilbertAlgebraicNonzero.det_nonzero_of_transcendental_pi
