import Hilbert18MinusReferenceMoments
import ReferenceCoefficientDecay
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace Hilbert18MinusCoefficientDecay
open HilbertBelowSymbol HilbertBelowSymbolDerivative Hilbert18MinusReferenceMoments ReferenceCoefficientDecay ReferencePollaczek ReferenceJointSeries ReferenceFullMomentBound GreenSmoothSymbol
open Hilbert18MinusKernel
set_option maxHeartbeats 1500000

theorem f_res_bound (d:ℝ) (hd:0≤d) (hd1:True):
    ∃ C≥0,∀ x:ℝ,|f ((beta d)) x|≤C*res x:=by
  let U0:=U ((beta d))
  have hU:=U_smooth _ (beta_lt_one d)
  let U1:=derivWithin U0 (Icc 0 4)
  have Huniq:UniqueDiffOn ℝ (Icc (0:ℝ) 4):=uniqueDiffOn_Icc (by norm_num)
  have hU1:ContDiffOn ℝ 2 U1 (Icc 0 4):=hU.derivWithin Huniq (by norm_num)
  obtain ⟨M,hM,hMb⟩:=compact_bound U1 hU1.continuousOn
  refine ⟨M,hM,?_⟩
  intro x
  have H := (convex_Icc (0:ℝ) 4).norm_image_sub_le_of_norm_derivWithin_le
    (hU.differentiableOn (by norm_num))
    (fun y hy => by simpa [Real.norm_eq_abs,U1] using hMb y hy)
    (by norm_num : (0:ℝ)∈Icc 0 4) (res_mem x)
  simpa [U_zero,Real.norm_eq_abs,abs_of_nonneg (res_pos x).le,U_res] using H
theorem b_decay (a : ℝ) (ha:0≤a) (ha1:True) : ∃ C≥0, ∀ j : ℕ, |b a (2*j)|≤C/((j:ℝ)+1) := by
  obtain ⟨C,hC,HC⟩ := f_res_bound a ha ha1
  refine ⟨4*C,by positivity,fun j => ?_⟩
  have H : |b a (2*j)|≤ C*(∫ x, d (2*j) x) := by
    unfold b
    rw [← Real.norm_eq_abs,← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_of_nonneg (ae_of_all _ (fun x => norm_nonneg _)) ((d_integrable (2*j)).const_mul C)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (p x (2*j))),abs_of_nonneg (w_nonneg x)]
    unfold ReferenceCoefficientDecay.d
    have HH := mul_le_mul_of_nonneg_right (HC x) (mul_nonneg (sq_nonneg (p x (2*j))) (w_nonneg x))
    convert HH using 1 <;> ring
  rw [d_reference] at H
  refine H.trans ((mul_le_mul_of_nonneg_left (GreenDiagonalBound.reference_green_diagonal_bound j) hC).trans_eq ?_)
  ring


#print axioms f_res_bound
#print axioms b_decay
end Hilbert18MinusCoefficientDecay
