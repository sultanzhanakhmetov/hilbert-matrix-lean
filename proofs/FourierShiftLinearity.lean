import FourierShiftSeries

open MeasureTheory Set Filter Complex
open scoped Topology FourierTransform
namespace FourierShiftLinearity
open FourierShiftFunctional FourierShiftSeries

theorem v_add (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    v (f+g) t=v f t+v g t := by
  have HI (h : ℝ → ℂ) (hh : Integrable h) :
      Integrable (fun x : ℝ => Complex.exp (((x*t:ℝ):ℂ)*I)*h x) := by
    apply Integrable.mono' hh.norm
      ((by fun_prop : Continuous (fun x : ℝ => Complex.exp (((x*t:ℝ):ℂ)*I))).aestronglyMeasurable.mul hh.aestronglyMeasurable)
    filter_upwards with x
    change ‖Complex.exp (((x*t:ℝ):ℂ)*I)*h x‖≤‖h x‖
    rw [norm_mul,norm_exp_ofReal_mul_I,one_mul]
  unfold v
  simp only [Pi.add_apply,mul_add]
  rw [integral_add (HI f hf) (HI g hg),smul_add]

theorem Phi_add (b : ℝ) (hb : 0<b) (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) :
    Phi b (f+g)=Phi b f+Phi b g := by
  unfold Phi
  simp_rw [v_add f g hf hg,mul_add]
  rw [integral_add (rest_v_integrable b hb f hf) (rest_v_integrable b hb g hg)]
  simp only [Pi.add_apply,smul_add]
  abel

theorem Phi_zero (b : ℝ) : Phi b (0:ℝ→ℂ)=0 := by
  unfold Phi v
  simp

#print axioms Phi_add
#print axioms Phi_zero
end FourierShiftLinearity
