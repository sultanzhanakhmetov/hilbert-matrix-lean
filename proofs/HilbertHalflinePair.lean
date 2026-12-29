import HilbertPivotPairingError
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertHalflinePair
open HilbertHalflineInput HilbertReciprocalCoercivity LogEmbeddingHilbert
set_option maxHeartbeats 1000000

theorem halfline_inner (x y:H) (u v:ℝ→ℝ)
    (hx:⇑x=ᵐ[volume]ext u) (hy:⇑y=ᵐ[volume]ext v) :
    ⟪x,y⟫_ℝ=∫ t in Ioi (0:ℝ),u t*v t := by
  rw [L2.inner_def,← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [hx,hy] with t h1 h2
  rw [h1,h2,RCLike.inner_apply']
  by_cases ht:0≤t
  · simp [HilbertHalflineInput.ext,Set.indicator_of_mem (mem_Ici.mpr ht)]
  · simp [HilbertHalflineInput.ext,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]

#print axioms halfline_inner
end HilbertHalflinePair
