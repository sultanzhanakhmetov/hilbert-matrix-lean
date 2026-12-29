import OneSidedWeightedKernel

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace Convolution
namespace OneSidedPowerMoments
open OneSidedConvolution OneSidedOperators WeightedConvolution OneSidedWeightedKernel
open LogEmbeddingVBound
set_option maxHeartbeats 1000000

theorem conv_mass (k l : ℝ→ℝ) (hk : Integrable k) (hl : Integrable l) :
    (∫ t,conv k l t)=(∫ t,k t)*(∫ t,l t) := by
  exact integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hk hl

theorem conv_nonneg (k l : ℝ→ℝ) (hk : ∀ t,0≤k t) (hl : ∀ t,0≤l t) (t : ℝ) :
    0≤conv k l t := integral_nonneg (fun u => mul_nonneg (hk u) (hl (t-u)))

theorem conv_support_pos (k l : ℝ→ℝ) (hk : ∀ t<0,k t=0) (hl : ∀ t<0,l t=0) (t : ℝ) (ht : t<0) :
    conv k l t=0 := by
  rw [conv_apply]
  apply integral_eq_zero_of_ae
  filter_upwards with u
  by_cases hu : u<0
  · simp [hk u hu]
  · simp [hl (t-u) (by linarith)]

theorem cpow_nonneg (k : ℝ→ℝ) (hk : ∀ t,0≤k t) (n : ℕ) : ∀ t,0≤cpow k n t := by
  induction n with
  | zero => exact hk
  | succ n ih => exact conv_nonneg _ _ ih hk

theorem cpow_support_pos (k : ℝ→ℝ) (hk : ∀ t<0,k t=0) (n : ℕ) : ∀ t<0,cpow k n t=0 := by
  induction n with
  | zero => exact hk
  | succ n ih => exact conv_support_pos _ _ ih hk

theorem cpow_mass (k : ℝ→ℝ) (hki : Integrable k) (n : ℕ) :
    Integrable (cpow k n) ∧ (∫ t,cpow k n t)=(∫ t,k t)^(n+1) := by
  induction n with
  | zero => simp [cpow,hki]
  | succ n ih =>
    simp only [cpow]
    exact ⟨conv_integrable_real _ _ ih.1 hki,by rw [conv_mass _ _ ih.1 hki,ih.2,pow_succ _ (n+1)]⟩

theorem cpow_weight_mass (k : ℝ→ℝ) (hk : MemLp k 2 volume) (hki : Integrable k)
    (hwk : MemLp (weight k) 2 volume) (hwki : Integrable (weight k)) (n : ℕ) :
    (∫ t,weight (cpow k n) t)=((n:ℝ)+1)*(∫ t,k t)^n*(∫ t,weight k t) := by
  induction n with
  | zero => simp [cpow]
  | succ n ih =>
    obtain ⟨hP,hPi,hW,hWi⟩ := cpow_all k hk hki hwk hwki n
    have H1 := conv_integrable_real _ _ hWi hki
    have H2 := conv_integrable_real _ _ hPi hwki
    simp only [cpow,weight_conv _ _ hP hk hW hwk,Pi.add_apply,Nat.cast_succ]
    rw [integral_add H1 H2,conv_mass _ _ hWi hki,conv_mass _ _ hPi hwki,ih,(cpow_mass k hki n).2,pow_succ]
    ring

theorem vp_nonneg (a t : ℝ) : 0≤vp a t := by
  by_cases ht : t∈Ici (0:ℝ)
  · simp [vp,Set.indicator_of_mem ht,v_nonneg_all]
  · simp [vp,Set.indicator_of_notMem ht]

theorem vp_support (a t : ℝ) (ht : t<0) : vp a t=0 := by simp [vp,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from not_le_of_gt ht)]

theorem vp_cpow_nonneg (a : ℝ) (n : ℕ) : ∀ t,0≤cpow (vp a) n t := cpow_nonneg _ (vp_nonneg a) n

theorem weight_vp_cpow_nonneg (a : ℝ) (n : ℕ) (t : ℝ) : 0≤weight (cpow (vp a) n) t := by
  by_cases ht : t<0
  · rw [weight,cpow_support_pos _ (vp_support a) n t ht,mul_zero]
  · exact mul_nonneg (le_of_not_gt ht) (vp_cpow_nonneg a n t)

theorem vp_cpow_norm_integral (a : ℝ) (n : ℕ) :
    (∫ t,‖cpow (vp a) n t‖)=(∫ t,vp a t)^(n+1) := by
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (vp_cpow_nonneg a n _)]
  exact (cpow_mass _ (vp_integrable a) n).2

theorem weight_vp_cpow_norm_integral (a : ℝ) (n : ℕ) :
    (∫ t,‖weight (cpow (vp a) n) t‖)=((n:ℝ)+1)*(∫ t,vp a t)^n*(∫ t,weight (vp a) t) := by
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (weight_vp_cpow_nonneg a n _)]
  exact cpow_weight_mass _ (vp_memLp a) (vp_integrable a) (weight_vp_memLp a) (weight_vp_integrable a) n

#print axioms cpow_mass
#print axioms cpow_weight_mass
#print axioms vp_cpow_norm_integral
#print axioms weight_vp_cpow_norm_integral
end OneSidedPowerMoments
