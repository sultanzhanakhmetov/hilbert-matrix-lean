import HilbertCriticalOneSided
import OneSidedAlgebra
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace HilbertCriticalOneSidedAlgebra
open OneSidedConvolution OneSidedOperators OneSidedAlgebra LogEmbeddingHilbert LogEmbeddingVAll LogEmbeddingVBound LogEmbeddingVPair LogEmbeddingFunctional ReferenceSymbolAnalytic LogEmbeddingHalfline HilbertCriticalConvolution HilbertCriticalOneSided
set_option maxHeartbeats 1500000

theorem conv_assoc_dom_crit (α : ℝ) (hα : 1/2≤α)
    (k l : ℝ→ℝ) (hk : MemLp k 2 volume) (hl : MemLp l 2 volume)
    (hld : ∀ u,‖l u‖≤HilbertStatement.v 0 u) (x : H) :
    conv (conv k l) (⇑x)=conv k (conv l (⇑x)) := by
  funext t
  have hNorm : MemLp (conv (fun u => ‖l u‖) (fun u => ‖x u‖)) 2 volume := by
    rw [← conv_congr _ (absInput_ae x)]
    exact dominated_memLp_crit α hα _ hl.norm (fun u => by simpa using hld u) (absInput x)
  let L := ContinuousLinearMap.mul ℝ ℝ
  have HE : ∀ (x y z : ℝ), L (L x y) z=L x (L y z) := by
    intro x y z
    change x*y*z=x*(y*z)
    ring
  unfold conv
  apply convolution_assoc L L L L HE hk.aestronglyMeasurable hl.aestronglyMeasurable (Lp.aestronglyMeasurable x)
  · exact Eventually.of_forall (conv_integrand k l hk hl)
  · exact Eventually.of_forall (conv_integrand _ _ hl.norm (Lp.memLp x).norm)
  · exact conv_integrand _ _ hk.norm hNorm t


theorem op_commute_crit (α : ℝ) (hα : 1/2≤α)
    (k l : ℝ→ℝ) (hk : MemLp k 2 volume) (hl : MemLp l 2 volume)
    (hkd : ∀ u,‖k u‖≤HilbertStatement.v 0 u) (hld : ∀ u,‖l u‖≤HilbertStatement.v 0 u) :
    Commute (convOp_crit α hα k hk hkd) (convOp_crit α hα l hl hld) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  have H1 := convOp_ae_crit α hα k hk hkd (convOp_crit α hα l hl hld x)
  have H2 := convOp_ae_crit α hα l hl hld (convOp_crit α hα k hk hkd x)
  rw [conv_congr _ (convOp_ae_crit α hα l hl hld x),← conv_assoc_dom_crit α hα k l hk hl hld x] at H1
  rw [conv_congr _ (convOp_ae_crit α hα k hk hkd x),← conv_assoc_dom_crit α hα l k hl hk hkd x] at H2
  rw [conv_comm k l] at H1
  exact H1.trans H2.symm


theorem V_commute_crit (α : ℝ) (hα : 1/2≤α) :
    Commute (Vp_crit α hα) (Vm_crit α hα) :=
  op_commute_crit α hα (vp 0) (vm 0) (vp_memLp 0) (vm_memLp 0) (vp_dom 0) (vm_dom 0)


theorem pos_conv_neg_zero_crit (α : ℝ) (hα : 1/2≤α) :
    posProj * (Vm_crit α hα * negProj)=0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  have Hk := convOp_ae_crit α hα (vm 0) (vm_memLp 0) (vm_dom 0) (negProj x)
  rw [conv_congr _ (negProj_ae x)] at Hk
  filter_upwards [posProj_ae (Vm_crit α hα (negProj x)),Hk,Lp.coeFn_zero ℝ 2 (volume:Measure ℝ)] with t ht h h0
  change posProj (Vm_crit α hα (negProj x)) t=(0:H) t
  rw [ht,h0]
  by_cases Ht : 0≤t
  · rw [Set.indicator_of_mem (show t∈Ici (0:ℝ) from Ht)]
    change Vm_crit α hα (negProj x) t=0
    change Vm_crit α hα (negProj x) t=conv (vm 0) ((Iio 0).indicator (⇑x)) t at h
    rw [h,conv_apply]
    apply integral_eq_zero_of_ae
    filter_upwards with u
    by_cases Hu : u<0
    · have Hz : t-u∉Iio (0:ℝ) := by change ¬ t-u<0; linarith
      rw [Set.indicator_of_notMem Hz]
      simp
    · simp [vm,Set.indicator_of_notMem (show u∉Iio (0:ℝ) from Hu)]
  · simp [Set.indicator_of_notMem (show t∉Ici (0:ℝ) from Ht)]


theorem neg_conv_pos_zero_crit (α : ℝ) (hα : 1/2≤α) :
    negProj * (Vp_crit α hα * posProj)=0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  have Hk := convOp_ae_crit α hα (vp 0) (vp_memLp 0) (vp_dom 0) (posProj x)
  rw [conv_congr _ (posProj_ae x)] at Hk
  filter_upwards [negProj_ae (Vp_crit α hα (posProj x)),Hk,Lp.coeFn_zero ℝ 2 (volume:Measure ℝ)] with t ht h h0
  change negProj (Vp_crit α hα (posProj x)) t=(0:H) t
  rw [ht,h0]
  by_cases Ht : t<0
  · rw [Set.indicator_of_mem (show t∈Iio (0:ℝ) from Ht)]
    change Vp_crit α hα (posProj x) t=0
    change Vp_crit α hα (posProj x) t=conv (vp 0) ((Ici 0).indicator (⇑x)) t at h
    rw [h,conv_apply]
    apply integral_eq_zero_of_ae
    filter_upwards with u
    by_cases Hu : 0≤u
    · have Hz : t-u∉Ici (0:ℝ) := by change ¬ 0≤t-u; linarith
      rw [Set.indicator_of_notMem Hz]
      simp
    · simp [vp,Set.indicator_of_notMem (show u∉Ici (0:ℝ) from Hu)]
  · simp [Set.indicator_of_notMem (show t∉Iio (0:ℝ) from Ht)]

#print axioms conv_assoc_dom_crit
#print axioms op_commute_crit
#print axioms V_commute_crit
#print axioms pos_conv_neg_zero_crit
#print axioms neg_conv_pos_zero_crit
end HilbertCriticalOneSidedAlgebra
