import HilbertHalflinePointwiseDecay
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertHalflineUniformDecay
open HilbertWeightedKernelPoint HilbertKWSymmetricBounds HilbertExpInputL1 OneSidedConvolution
set_option maxHeartbeats 1000000
theorem uniform_decay (k z : ℝ→ℝ) (hk : AEStronglyMeasurable k volume)
    (δ r C : ℝ) (hδ : 0<δ) (hr : δ<r) (hC : 0≤C)
    (Hk : ∀ t,|k t|≤C*Real.exp (-r*|t|))
    (M : ℝ) (hM : 0≤M)
    (hz : MemLp z 2 volume) (HZ : MemLp (fun t=>Real.exp (δ*max 0 t)*z t) 2 volume)
    (HN : eLpNorm (fun t=>Real.exp (δ*max 0 t)*z t) 2 volume≤ENNReal.ofReal M) :
    ∀ t:ℝ,|∫ u in Ici (0:ℝ),k (t-u)*z u|≤
      (‖((weighted_mem k hk r δ C hδ.le hr hC Hk).2).toLp (fun t=>Real.exp (δ*|t|)*|k t|)‖*M)*Real.exp (-δ*t) := by
  let z0 := (Ici (0:ℝ)).indicator z
  have hz0 : MemLp z0 2 volume := hz.indicator measurableSet_Ici
  obtain ⟨Hz0,HZi⟩:=weighted_halfline_input z δ hδ HZ
  have K := (weighted_mem k hk r δ C hδ.le hr hC Hk).2
  have Habs := (weighted_mem k hk r 0 C (by norm_num) (by linarith) hC Hk).2
  have hk0 : MemLp k 2 volume :=
    (memLp_norm_iff hk).mp (by simpa [Real.norm_eq_abs] using Habs)
  have Z : MemLp (fun t=>Real.exp (δ*t)*|z0 t|) 2 volume := by
    have H:=Hz0.norm
    have E : (fun t=>‖Real.exp (δ*|t|)*z0 t‖)=(fun t=>Real.exp (δ*t)*|z0 t|) := by
      funext t
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      by_cases ht:0≤t
      · rw [abs_of_nonneg ht]
      · simp [z0,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]
    rwa [E] at H
  have Hnorm : eLpNorm (fun t=>Real.exp (δ*t)*|z0 t|) 2 volume≤ENNReal.ofReal M := by
    refine (eLpNorm_mono_ae (Eventually.of_forall (fun t=>?_))).trans HN
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    by_cases ht:0≤t
    · simp [z0,Set.indicator_of_mem (mem_Ici.mpr ht),max_eq_right ht]
    · simp [z0,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]
      positivity
  have HZn : ‖Z.toLp (fun t=>Real.exp (δ*t)*|z0 t|)‖≤M := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top Hnorm).trans_eq (ENNReal.toReal_ofReal hM)
  let M0:=‖K.toLp (fun t=>Real.exp (δ*|t|)*|k t|)‖*M
  intro t
  have E : conv k z0 t=∫ u in Ici (0:ℝ),k (t-u)*z u := by
    rw [conv_apply,← integral_indicator measurableSet_Ici,← integral_sub_left_eq_self (fun u=>k u*z0 (t-u)) volume t]
    apply integral_congr_ae
    filter_upwards with u
    rw [show t-(t-u)=u by ring]
    by_cases hu:u∈Ici (0:ℝ)
    · simp [z0,Set.indicator_of_mem hu]
    · simp [z0,Set.indicator_of_notMem hu]
  have H := pointwise_bound k z0 δ hδ.le hk0 hz0 K Z t
  rw [E] at H
  have Hbound : Real.exp (δ*t)*|∫ u in Ici (0:ℝ),k (t-u)*z u|≤M0 := H.trans (mul_le_mul_of_nonneg_left HZn (norm_nonneg _))
  have H' : |∫ u in Ici (0:ℝ),k (t-u)*z u|≤M0/Real.exp (δ*t) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm,M0] using Hbound)
  rw [div_eq_mul_inv,← Real.exp_neg] at H'
  rw [show -(δ*t)= -δ*t by ring] at H'
  exact H'


#print axioms uniform_decay
end HilbertHalflineUniformDecay
