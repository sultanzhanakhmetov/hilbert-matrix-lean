import HilbertExpClipMultiplication
import HilbertWeightConjugation
open Filter Set
open scoped Topology
namespace HilbertExpClipRatio
open HilbertExpClipMultiplication
set_option maxHeartbeats 1000000

theorem exp_abs_sub (x d : ℝ) (hd : |x|≤d) : |Real.exp x-1|≤Real.exp d-1 := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr h))]
    exact sub_le_sub_right (Real.exp_le_exp.mpr ((le_abs_self x).trans hd)) _
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h))]
    have H : 2≤Real.exp x+Real.exp (-x) := by
      linarith [Real.add_one_le_exp x,Real.add_one_le_exp (-x)]
    have H' := Real.exp_le_exp.mpr ((neg_le_abs x).trans hd)
    linarith

theorem ratio_bound (δ L t u : ℝ) (hδ : 0≤δ) :
    |weight δ L t*recip δ L u-1|≤Real.exp (δ*|t-u|)-1 := by
  unfold weight recip
  rw [← Real.exp_add]
  apply exp_abs_sub
  have H := HilbertWeightConjugation.clip_lipschitz L t u
  change |clip L t-clip L u|≤|t-u| at H
  rw [show δ*clip L t+ -δ*clip L u=δ*(clip L t-clip L u) by ring,abs_mul,abs_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_left H hδ

#print axioms ratio_bound
end HilbertExpClipRatio
