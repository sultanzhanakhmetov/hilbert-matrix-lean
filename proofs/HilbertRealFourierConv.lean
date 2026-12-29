import ScalarFourierConvolution
import OneSidedWeightedKernel
open Filter Set MeasureTheory Complex
open scoped Topology ENNReal
namespace HilbertRealFourierConv
open ScalarFourierConvolution OneSidedConvolution
set_option maxHeartbeats 1500000

noncomputable def transform (f:ℝ→ℝ) (a:ℝ):ℂ := FT (fun t=>(f t:ℂ)) (-a)

theorem cast_conv (f g:ℝ→ℝ) (hf:MemLp f 2 volume) (hg:MemLp g 2 volume) :
    (fun t=>(conv f g t:ℂ))=convC (fun t=>(f t:ℂ)) (fun t=>(g t:ℂ)) := by
  funext t
  rw [conv_apply,convC_apply]
  have E : (∫ u:ℝ,((f u*g (t-u):ℝ):ℂ))=((∫ u:ℝ,f u*g (t-u)):ℝ) := integral_ofReal
  rw [← E]
  apply integral_congr_ae
  filter_upwards with u
  push_cast
  rfl

theorem transform_conv (f g:ℝ→ℝ) (hf:Integrable f) (hg:Integrable g)
    (hf2:MemLp f 2 volume) (hg2:MemLp g 2 volume) (a:ℝ) :
    transform (conv f g) a=transform f a*transform g a := by
  unfold transform
  rw [cast_conv f g hf2 hg2]
  exact FT_conv _ _ (Complex.ofRealCLM.integrable_comp hf) (Complex.ofRealCLM.integrable_comp hg) (-a)

theorem transform_congr (f g:ℝ→ℝ) (h:f=ᵐ[volume]g) (a:ℝ) : transform f a=transform g a := by
  unfold transform FT twist
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]

#print axioms transform_conv
#print axioms transform_congr
end HilbertRealFourierConv
