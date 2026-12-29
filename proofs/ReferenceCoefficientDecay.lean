import ReferenceSymbolDecay
import ReferenceFourierMoments
import ReferenceDiagonal
import GreenSmoothTraceReduction

open MeasureTheory Set Filter NuclearTrace NuclearSeries GreenTraceShift
open scoped Topology InnerProductSpace ENNReal
namespace ReferenceCoefficientDecay
open ReferencePollaczek ReferenceJointSeries ReferenceFullMomentBound ReferenceFourierMoments
open GreenSmoothSymbol GreenSmoothFunctional ReferenceDiagonal GreenSmoothTraceReduction
open FourierIdentity InfiniteGreenSpectral
set_option maxHeartbeats 1000000

noncomputable def d (n : ℕ) (x : ℝ) := res x*(p x n)^2*ReferenceJointSeries.w x

theorem d_integrable (n : ℕ) : Integrable (d n) := by
  apply Integrable.mono' ((diagonal_integrable n).const_mul 4)
  · have hw : Continuous ReferenceJointSeries.w := by
      unfold ReferenceJointSeries.w
      exact Continuous.inv₀ (by fun_prop) (fun x => (Real.cosh_pos _).ne')
    have hr : Continuous res := by
      unfold res
      exact Continuous.inv₀ (by fun_prop) (fun x => by positivity)
    exact ((hr.mul ((p_continuous n).pow 2)).mul hw).aestronglyMeasurable
  · filter_upwards with x
    unfold d
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (res_pos x).le (sq_nonneg _)) (w_nonneg x))]
    have H := mul_le_mul_of_nonneg_right (res_mem x).2 (mul_nonneg (sq_nonneg (p x n)) (w_nonneg x))
    convert H using 1 <;> ring

theorem d_even (n : ℕ) (x : ℝ) : d n (-x)=d n x := by
  have H : ((-1:ℝ)^n)^2=1 := by rw [← pow_mul,show n*2=2*n by omega,pow_mul]; norm_num
  unfold d res ReferenceJointSeries.w
  rw [neg_sq,p_parity,mul_pow,H,one_mul,show Real.pi*(-x)= -(Real.pi*x) by ring,Real.cosh_neg]

theorem d_half (n : ℕ) : (∫ x, d n x)=2*(∫ x in Ioi (0:ℝ),d n x) := by
  have H := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) (d_integrable n)
  rw [compl_Ioi,← neg_zero,← integral_comp_neg_Ioi,neg_zero] at H
  simp_rw [d_even] at H
  linarith

theorem d_reference (j : ℕ) : (∫ x, d (2*j) x) =
    ⟪canonicalBasis j,greenOp (1/2) (by norm_num) (canonicalBasis j)⟫_ℝ := by
  have H := reference_diagonal (powU 0) (powU_C3 0) j
  rw [smoothOp_pow] at H
  simp only [Nat.zero_add,pow_one] at H
  rw [d_half,H]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  unfold d ReferenceJointSeries.w powU
  simp [div_eq_mul_inv]

theorem b_decay (a : ℝ) : ∃ C≥0, ∀ j : ℕ, |b a (2*j)|≤C/((j:ℝ)+1) := by
  obtain ⟨C,hC,HC⟩ := ReferenceSymbolDecay.f_res_bound a
  refine ⟨4*C,by positivity,fun j => ?_⟩
  have H : |b a (2*j)|≤ C*(∫ x, d (2*j) x) := by
    unfold b
    rw [← Real.norm_eq_abs,← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_of_nonneg (ae_of_all _ (fun x => norm_nonneg _)) ((d_integrable (2*j)).const_mul C)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (p x (2*j))),abs_of_nonneg (w_nonneg x)]
    unfold d
    have HH := mul_le_mul_of_nonneg_right (HC x) (mul_nonneg (sq_nonneg (p x (2*j))) (w_nonneg x))
    convert HH using 1 <;> ring
  rw [d_reference] at H
  refine H.trans ((mul_le_mul_of_nonneg_left (GreenDiagonalBound.reference_green_diagonal_bound j) hC).trans_eq ?_)
  ring

#print axioms d_integrable
#print axioms d_reference
#print axioms b_decay
end ReferenceCoefficientDecay
