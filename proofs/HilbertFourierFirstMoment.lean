import HilbertCriticalMoments
import FourierPositiveFactor
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertFourierFirstMoment
open HilbertRealFourierConv ScalarFourierConvolution
set_option maxHeartbeats 1500000

theorem transform_derivative_zero (f:ℝ→ℝ) (hf:Integrable f) (hm:Integrable (fun t=>t*f t)) :
    HasDerivAt (transform f) (I*((∫ t:ℝ,t*f t:ℝ):ℂ)) 0 := by
  let F:ℝ→ℝ→ℂ:=fun x t=>Complex.exp (((x*t:ℝ):ℂ)*I)*(f t:ℂ)
  let F':ℝ→ℝ→ℂ:=fun x t=>I*(t:ℂ)*Complex.exp (((x*t:ℝ):ℂ)*I)*(f t:ℂ)
  have EI:∀ x:ℝ,Integrable (F x) := by
    intro x
    apply Integrable.mono' hf.norm ((by fun_prop : Continuous (fun t:ℝ=>Complex.exp (((x*t:ℝ):ℂ)*I))).aestronglyMeasurable.mul (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable))
    filter_upwards with t
    simp [F,norm_mul,Complex.norm_exp,Complex.mul_re]
  have Hder (x t:ℝ):HasDerivAt (fun x=>F x t) (F' x t) x := by
    have H:=(((HilbertWaveFrequency.ofReal_hasDeriv x).mul_const (t:ℂ)).mul_const I).cexp.mul_const (f t:ℂ)
    convert H using 1 <;> simp [F,F'] <;> push_cast <;> ring <;> simp
  have Hbd (x t:ℝ):‖F' x t‖≤|t*f t|:=by simp [F',norm_mul,Complex.norm_exp,Complex.mul_re,abs_mul]
  have HD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F')
    (bound:=fun t=>|t*f t|) (μ:=volume) (ε:=1)
    (by norm_num) (Filter.Eventually.of_forall (fun x=>(EI x).aestronglyMeasurable)) (EI 0)
    ?_ ?_ hm.abs ?_).2
  · have H0 : (∫ t:ℝ,F' 0 t)=I*((∫ t:ℝ,t*f t:ℝ):ℂ) := by
      unfold F'
      simp only [zero_mul,ofReal_zero,Complex.exp_zero,mul_one]
      rw [← integral_complex_ofReal,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      push_cast
      ring
    rw [H0] at HD
    convert HD using 1
    funext x
    unfold transform FT twist phase F
    congr 1
    funext t
    rw [neg_neg]
  · have Hm:=Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable
    apply ((aestronglyMeasurable_const.mul Hm)).congr
    filter_upwards with t
    simp [F'];push_cast;ring
  · filter_upwards with t
    intro x _
    exact Hbd x t
  · filter_upwards with t
    intro x _
    exact Hder x t

#print axioms transform_derivative_zero
end HilbertFourierFirstMoment
