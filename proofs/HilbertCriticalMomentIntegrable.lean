import HilbertSquareSampling
import HilbertCriticalFirstMoment
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertCriticalMomentIntegrable
open HilbertSquareSampling
set_option maxHeartbeats 1500000

theorem first_moment_integrable (δ D:ℝ) (hδ:0<δ) (hD:0≤D) (q:ℝ→ℝ)
    (Hq:∀ t≥0,|q t|≤D*Real.exp (-δ*t)) (hc:ContinuousOn q (Ici 0)) :
    Integrable (fun t:ℝ=>t*HilbertHalflineInput.ext q t) := by
  have E:(fun t:ℝ=>t*HilbertHalflineInput.ext q t)=(Ici (0:ℝ)).indicator (fun t=>t*q t) := by
    funext t
    by_cases ht:0≤t
    · simp [HilbertHalflineInput.ext,Set.indicator_of_mem (mem_Ici.mpr ht)]
    · simp [HilbertHalflineInput.ext,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]
  rw [E,integrable_indicator_iff measurableSet_Ici,integrableOn_Ici_iff_integrableOn_Ioi]
  have H := (integrableOn_exp_mul_Ioi (show -(δ/2)<0 by linarith) 0).const_mul (D*(1+2/δ))
  have hc' : ContinuousOn (fun t:ℝ=>t*q t) (Ici 0):=continuousOn_id.mul hc
  apply H.mono' ((hc'.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.le]
  have Haux:=mul_le_mul_of_nonneg_left (linear_decay_absorb δ t hδ ht.le) hD
  calc
    _ ≤ t*(D*Real.exp (-δ*t)):=mul_le_mul_of_nonneg_left (Hq t ht.le) ht.le
    _ ≤ D*((1+t)*Real.exp (-δ*t)):=by
      rw [show t*(D*Real.exp (-δ*t))=D*(t*Real.exp (-δ*t)) by ring]
      gcongr
      linarith
    _ ≤ _ := Haux.trans_eq (by ring)

#print axioms first_moment_integrable
end HilbertCriticalMomentIntegrable
