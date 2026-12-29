import HilbertBelowIntegrable
import WeightedConvolution
open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertBelowLp
open HilbertBelowKernel HilbertBelowKernelDecay HilbertBelowIntegrable WeightedConvolution OneSidedConvolution LogEmbeddingHilbert LogEmbeddingVPair LogEmbeddingVIdentify
set_option maxHeartbeats 1500000

theorem w_bdd (a:ℝ) (ha:0<a) (ha1:a<1):∃ C≥0,∀ t:ℝ,‖w a t‖≤C:=by
  obtain ⟨C,hC,H⟩:=w_bound a ha ha1
  refine ⟨C,hC.le,?_⟩
  intro t
  have E:w a t=w a |t|:=by rcases le_or_gt 0 t with h|h;rw [abs_of_nonneg h];rw [abs_of_neg h,w_even]
  rw [E,Real.norm_eq_abs]
  exact (H (|t|) (abs_nonneg _)).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by have H:0≤min a (1/2):=le_min ha.le (by norm_num);nlinarith [abs_nonneg t])))

theorem w_memLp (a:ℝ) (ha:0<a) (ha1:a<1):MemLp (w a) 2 volume:=by
  have HI:=w_integrable a ha ha1
  obtain ⟨C,hC,HC⟩:=w_bdd a ha ha1
  rw [memLp_two_iff_integrable_sq HI.aestronglyMeasurable]
  simpa [pow_two] using HI.bdd_mul HI.aestronglyMeasurable ⟨_,HC⟩

theorem w_row_memLp (a t:ℝ) (ha:0<a) (ha1:a<1):MemLp (fun u=>w a (t-u)) 2 volume:=
  memLp_translate (w_memLp a ha ha1) t

noncomputable def row (a t:ℝ) (ha:0<a) (ha1:a<1):H:=(w_row_memLp a t ha ha1).toLp (fun u=>w a (t-u))

theorem conv_inner (a t:ℝ) (ha:0<a) (ha1:a<1) (x:H):conv (w a) (⇑x) t=⟪x,row a t ha ha1⟫_ℝ:=by
  rw [row,inner_toLp_ae]
  unfold conv
  change (∫ u:ℝ,w a u*x (t-u))=_
  have H := integral_sub_left_eq_self (fun u => w a u*x (t-u)) volume t
  rw [← H]
  apply integral_congr_ae
  filter_upwards with u
  rw [show t-(t-u)=u by ring]

theorem conv_continuous_input (a t:ℝ) (ha:0<a) (ha1:a<1):Continuous (fun x:H=>conv (w a) (⇑x) t):=by
  simp_rw [conv_inner a t ha ha1]
  exact continuous_id.inner continuous_const

theorem conv_memLp_L1 (a:ℝ) (ha:0<a) (ha1:a<1) (x:H) (hx:Integrable (⇑x)):MemLp (conv (w a) (⇑x)) 2 volume:=
  conv_L1L2_memLp _ _ (w_memLp a ha ha1) (Lp.memLp x) (w_integrable a ha ha1) hx

#print axioms w_bdd
#print axioms w_memLp
#print axioms w_row_memLp
#print axioms conv_inner
#print axioms conv_continuous_input
#print axioms conv_memLp_L1
end HilbertBelowLp
