import HilbertReciprocalConvolution
import LogEmbeddingHalfline
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertHalflinePoint
open HilbertReciprocalConvolution HilbertReciprocalCoercivity HilbertKernelRegularity
  OneSidedConvolution LogEmbeddingHilbert LogEmbeddingHalfline CoerciveCompression
set_option maxHeartbeats 1500000

theorem Khalf_ae (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (x : H) :
    ⇑(Khalf a α hα x)=ᵐ[volume]fun t=>x t+(Ici (0:ℝ)).indicator
      (fun t=>∫ u in Ici (0:ℝ),kernel a (t-u)*x u) t := by
  let y:=posProj x
  have Hconv : ∀ t:ℝ,conv (kernel a) (⇑y) t=∫ u in Ici (0:ℝ),kernel a (t-u)*x u := by
    intro t
    rw [conv_apply]
    have H:=integral_sub_left_eq_self (fun u=>kernel a u*y (t-u)) volume t
    rw [← H]
    rw [← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards [posProj_ae x] with u hu
    rw [show t-(t-u)=u by ring]
    change kernel a (t-u)*y u=_
    rw [show y u=(Ici (0:ℝ)).indicator (⇑x) u from hu]
    by_cases h:u∈Ici (0:ℝ)
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  unfold Khalf extended
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.one_apply]
  filter_upwards [posProj_ae (LogEmbeddingFunctional.slim α hα (m a) y),slim_m_ae a α ha hα y,
    posProj_ae x,Lp.coeFn_add (posProj (LogEmbeddingFunctional.slim α hα (m a) y)) x,
    Lp.coeFn_sub (posProj (LogEmbeddingFunctional.slim α hα (m a) y)+x) y] with t h1 h2 h3 h4 h5
  rw [h5]
  simp only [Pi.sub_apply]
  rw [h4]
  simp only [Pi.add_apply]
  rw [h1]
  change (Ici (0:ℝ)).indicator (⇑(LogEmbeddingFunctional.slim α hα (m a) y)) t+x t-y t=_
  by_cases h:t∈Ici (0:ℝ)
  · simp only [Set.indicator_of_mem h] at h3 ⊢
    rw [h2,Hconv,h3]
    ring
  · simp only [Set.indicator_of_notMem h] at h3 ⊢
    rw [show y t=0 from h3]
    ring

#print axioms Khalf_ae
end HilbertHalflinePoint
