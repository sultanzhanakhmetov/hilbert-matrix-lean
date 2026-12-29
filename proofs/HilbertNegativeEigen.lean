import HilbertWienerHopfInverse
import HilbertSpectralInput
import OneSidedWeightedKernel
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertNegativeEigen
open HilbertSpectralInput OneSidedOperators OneSidedConvolution LogEmbeddingHilbert LogEmbeddingHalfline
  HilbertHalflineInput OneSidedWeightedKernel
set_option maxHeartbeats 1500000

noncomputable def moment (a:ℝ):ℝ := ∫ t:ℝ,vm a t*Real.exp (t/2)

theorem source_projections (u:H) (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) :
    posProj u=u ∧ negProj u=0 := by
  constructor
  · apply Lp.ext
    filter_upwards [posProj_ae u,hu] with t h1 h2
    rw [h1]
    by_cases ht:0≤t
    · simp [Set.indicator_of_mem (mem_Ici.mpr ht)]
    · simp [Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht),h2,HilbertHalflineInput.ext]
  · apply Lp.ext
    filter_upwards [negProj_ae u,hu,Lp.coeFn_zero ℝ 2 volume] with t h1 h2 h0
    rw [h1,h0]
    by_cases ht:t<0
    · simp [Set.indicator_of_mem (mem_Iio.mpr ht),h2,HilbertHalflineInput.ext,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from not_le_of_gt ht)]
    · simp [Set.indicator_of_notMem (show t∉Iio (0:ℝ) from ht)]

theorem negative_eigen (a α:ℝ) (ha:0<a) (hα:1/2≤α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) :
    posProj (Vm a α ha hα u)=moment a • u := by
  apply Lp.ext
  filter_upwards [posProj_ae (Vm a α ha hα u),convOp_ae a α ha hα (vm a) (vm_memLp a) (vm_dom a) u,
    hu,Lp.coeFn_smul (moment a) u] with t h1 h2 h3 h4
  change (posProj (Vm a α ha hα u)) t=(moment a • u:H) t
  rw [h1,h4,Pi.smul_apply,smul_eq_mul,h3]
  by_cases ht:0≤t
  · simp only [Set.indicator_of_mem (mem_Ici.mpr ht),HilbertHalflineInput.ext]
    change Vm a α ha hα u t=moment a*spectralU t
    change Vm a α ha hα u t=conv (vm a) (⇑u) t at h2
    rw [h2,conv_congr _ hu,conv_apply,moment,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz:z<0
    · have H:0≤t-z:=by linarith
      simp only [HilbertHalflineInput.ext,Set.indicator_of_mem (mem_Ici.mpr H),spectralU]
      rw [show -(t-z)/2=z/2+(-t/2) by ring,Real.exp_add]
      ring
    · simp [vm,Set.indicator_of_notMem (show z∉Iio (0:ℝ) from hz)]
  · simp [Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht),HilbertHalflineInput.ext]

#print axioms source_projections
#print axioms negative_eigen
end HilbertNegativeEigen
