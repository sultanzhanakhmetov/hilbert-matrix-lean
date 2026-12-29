import WeightedConvolution
import OneSidedOperators
import FourierPositiveFactor

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace OneSidedWeightedKernel
open WeightedConvolution OneSidedConvolution OneSidedOperators LogEmbeddingVBound
set_option maxHeartbeats 1000000

theorem vp_integrable (a : ℝ) : Integrable (vp a) := by
  rw [vp,integrable_indicator_iff measurableSet_Ici]
  exact (FourierPair.v_integrable a).integrableOn
theorem vm_integrable (a : ℝ) : Integrable (vm a) := by
  rw [vm,integrable_indicator_iff measurableSet_Iio]
  exact (FourierPair.v_integrable a).integrableOn

theorem weight_vp_eq (a : ℝ) :
    weight (vp a)=(Ioi (0:ℝ)).indicator (fun t => t*HilbertStatement.v a t) := by
  funext t
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · simp [weight,vp,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from not_le_of_gt ht),
      Set.indicator_of_notMem (show t∉Ioi (0:ℝ) from not_lt_of_ge ht.le)]
  · simp [weight,vp]
  · simp [weight,vp,Set.indicator_of_mem (show t∈Ici (0:ℝ) from ht.le),
      Set.indicator_of_mem (show t∈Ioi (0:ℝ) from ht)]

theorem weight_vp_integrable (a : ℝ) : Integrable (weight (vp a)) := by
  rw [weight_vp_eq,integrable_indicator_iff measurableSet_Ioi]
  exact FourierPositiveFactor.tv_integrable a

theorem weight_vp_bdd (a t : ℝ) : ‖weight (vp a) t‖≤8+a^2 := by
  rw [weight_vp_eq]
  by_cases ht : 0<t
  · rw [Set.indicator_of_mem (show t∈Ioi (0:ℝ) from ht),Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ht.le (HilbertStatement.v_nonneg a t ht))]
    by_cases ht1 : t≤1
    · have Hv := HilbertStatement.v_small_bound a t ht ht1
      nlinarith [mul_le_mul_of_nonneg_left Hv ht.le,sq_nonneg a,mul_nonneg
        (sub_nonneg.mpr ht1) (show 0≤2+a^2 by positivity)]
    · have Hv := HilbertStatement.v_tail_bound a t (by linarith)
      have H : t*Real.exp (-t)≤1 := by
        rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos t)]
        linarith [Real.add_one_le_exp t]
      nlinarith [mul_le_mul_of_nonneg_left Hv ht.le,sq_nonneg a]
  · rw [Set.indicator_of_notMem (show t∉Ioi (0:ℝ) from ht),norm_zero]
    positivity

theorem weight_vp_memLp (a : ℝ) : MemLp (weight (vp a)) 2 volume := by
  have HI := weight_vp_integrable a
  rw [memLp_two_iff_integrable_sq HI.aestronglyMeasurable]
  simpa [pow_two] using HI.bdd_mul HI.aestronglyMeasurable ⟨_,weight_vp_bdd a⟩

/-- The continuous part of a positive convolution power, indexed starting at one. -/
noncomputable def cpow (k : ℝ→ℝ) : ℕ→ℝ→ℝ
  | 0 => k
  | n+1 => conv (cpow k n) k

theorem cpow_all (k : ℝ→ℝ) (hk : MemLp k 2 volume) (hki : Integrable k)
    (hwk : MemLp (weight k) 2 volume) (hwki : Integrable (weight k)) (n : ℕ) :
    MemLp (cpow k n) 2 volume ∧ Integrable (cpow k n) ∧
    MemLp (weight (cpow k n)) 2 volume ∧ Integrable (weight (cpow k n)) := by
  induction n with
  | zero => exact ⟨hk,hki,hwk,hwki⟩
  | succ n ih =>
    obtain ⟨hP,hPi,hW,hWi⟩ := ih
    have HP := conv_L1L2_memLp _ _ hP hk hPi hki
    have HPi := conv_integrable_real _ _ hPi hki
    have H1 := conv_L1L2_memLp _ _ hW hk hWi hki
    have H2 := conv_L1L2_memLp _ _ hP hwk hPi hwki
    have H1i := conv_integrable_real _ _ hWi hki
    have H2i := conv_integrable_real _ _ hPi hwki
    simp only [cpow,weight_conv _ _ hP hk hW hwk]
    exact ⟨HP,HPi,H1.add H2,H1i.add H2i⟩

theorem vp_cpow_all (a : ℝ) (n : ℕ) :
    MemLp (cpow (vp a) n) 2 volume ∧ Integrable (cpow (vp a) n) ∧
    MemLp (weight (cpow (vp a) n)) 2 volume ∧ Integrable (weight (cpow (vp a) n)) :=
  cpow_all _ (vp_memLp a) (vp_integrable a) (weight_vp_memLp a) (weight_vp_integrable a) n

#print axioms weight_vp_memLp
#print axioms cpow_all
#print axioms vp_cpow_all
end OneSidedWeightedKernel
