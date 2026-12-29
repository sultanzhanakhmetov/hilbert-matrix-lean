import Hilbert18RankPhaseApprox
import Hilbert18FinRankBounds
import Hilbert18RankRounding
open Filter Set
open scoped Topology
namespace Hilbert18RankLipschitz
open Hilbert18RankPhaseApprox Hilbert18FinRankBounds Hilbert18RankRounding Hilbert18FirstProxy Hilbert18ThresholdLipschitz Hilbert18GridIndex Hilbert18GridCount Hilbert18RankFrequency Hilbert18PhaseRoots Hilbert18PhaseSlope Hilbert18PhaseLabels Hilbert18Statement Hilbert18RootCountProduct Hilbert18CosineRootControl Hilbert18FrequencyZeros Hilbert18RelativeRankFinal Hilbert18RelativeThreshold Hilbert18ProbeControl HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 2000000

theorem theta_abs_lipschitz (α B C u v:ℝ) (ha:1/2≤α) (hu:u∈Icc 0 B) (hv:v∈Icc 0 B)
    (HC:∀ a∈Icc 0 B,|thetaSlope α a|≤C):|theta α v-theta α u|≤C*|v-u| := by
  rcases le_total u v with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact theta_lipschitz α B C u v ha hu hv h HC
  · rw [abs_sub_comm,abs_sub_comm v u,abs_of_nonneg (sub_nonneg.mpr h)]
    exact theta_lipschitz α B C v u ha hv hu h HC

theorem phase_abs_lipschitz (α B C L u v:ℝ) (ha:1/2≤α) (hL:0≤L) (hu:u∈Icc 0 B) (hv:v∈Icc 0 B)
    (HC:∀ a∈Icc 0 B,|thetaSlope α a|≤C):
    |phaseL α L v-phaseL α L u|≤(L+C)*|v-u| := by
  unfold phaseL
  rw [show L*v+theta α v-(L*u+theta α u)=L*(v-u)+(theta α v-theta α u) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hL]
  exact (add_le_add_left (theta_abs_lipschitz α B C u v ha hu hv HC) _).trans_eq (by ring)

#print axioms theta_abs_lipschitz
#print axioms phase_abs_lipschitz
end Hilbert18RankLipschitz
