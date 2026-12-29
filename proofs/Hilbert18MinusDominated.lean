import Hilbert18MinusConvolution
open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace Hilbert18MinusDominated
open Hilbert18MinusKernel Hilbert18MinusKernelSign Hilbert18MinusLp Hilbert18MinusConvolution LogEmbeddingHilbert OneSidedConvolution LogEmbeddingFunctional HilbertBelowSymbol
open Hilbert18MinusKernel
set_option maxHeartbeats 1500000

theorem dominated_conv (d:ℝ) (hd:0≤d) (hd1:True)
    (k:ℝ→ℝ) (hk:MemLp k 2 volume) (hkv:∀ u,‖k u‖≤|w d u|) (x:H) (t:ℝ):
    ‖conv k (⇑x) t‖≤σ d*conv (w d) (⇑(absInput x)) t:=by
  have HP:=conv_integrand (fun u=>|w d u|) (fun u=>‖x u‖) (w_memLp d hd hd1).norm (Lp.memLp x).norm t
  rw [conv_congr _ (absInput_ae x),conv_apply,conv_apply,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  have E: (fun u:ℝ=>σ d*(w d u*‖x (t-u)‖))=(fun u=>|w d u| *‖x (t-u)‖):=by
    funext u;rw [abs_w_eq d u hd hd1];ring
  rw [E]
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _=>norm_nonneg _)) HP
  filter_upwards with u
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hkv u) (norm_nonneg _)

theorem dominated_memLp (d:ℝ) (hd:0≤d) (hd1:True) (α:ℝ) (hα:1/2≤α)
    (k:ℝ→ℝ) (hk:MemLp k 2 volume) (hkv:∀ u,‖k u‖≤|w d u|) (x:H):
    MemLp (conv k (⇑x)) 2 volume:=by
  have H:=convV_memLp_all_below d hd hd1 α hα (absInput x)
  apply H.norm.mono' (conv_meas k _ hk.aestronglyMeasurable (Lp.aestronglyMeasurable x))
  filter_upwards with t
  refine (dominated_conv d hd hd1 k hk hkv x t).trans ?_

  calc
    _ ≤ |σ d*conv (w d) (⇑(absInput x)) t|:=le_abs_self _
    _ = _:=by rw [abs_mul,sigma_abs,one_mul,Real.norm_eq_abs]

#print axioms dominated_conv
#print axioms dominated_memLp
end Hilbert18MinusDominated
