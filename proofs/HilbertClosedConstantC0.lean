import HilbertClosedConstantFinal
open Complex
namespace HilbertClosedConstantC0
open HilbertClosedConstantFinal HilbertCriticalConstants
set_option maxHeartbeats 1000000

theorem zeta_derivative_neg_one_real : (deriv riemannZeta (-1)).im=0:=by
  have H:=congrArg Complex.im C0_log_closed
  simp [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.div_im,Complex.normSq_apply] at H
  have Hlog:Complex.log (2:ℂ)=(Real.log 2:ℂ):=(Complex.ofReal_log (by norm_num:0≤(2:ℝ))).symm
  rw [Hlog,Complex.ofReal_im] at H
  linarith

theorem C0_closed :
    Tcrit 0/Real.sqrt Real.pi=(2:ℝ)^((3:ℝ)/4)*Real.pi^((3:ℝ)/2)*
      Real.exp (9/2*(deriv riemannZeta (-1)).re)/(Real.Gamma (1/4))^2:=by
  have H:=congrArg Complex.re C0_log_closed
  simp [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.div_re,Complex.normSq_apply] at H
  have hπ:0<Real.pi:=Real.pi_pos
  have hΓ:0<Real.Gamma (1/4):=Real.Gamma_pos_of_pos (by norm_num)
  have hT:0<Tcrit 0/Real.sqrt Real.pi:=div_pos (Tcrit_pos 0) (Real.sqrt_pos.mpr Real.pi_pos)
  have hR:0<(2:ℝ)^((3:ℝ)/4)*Real.pi^((3:ℝ)/2)*Real.exp (9/2*(deriv riemannZeta (-1)).re)/(Real.Gamma (1/4))^2:=by positivity
  have Hlog:Complex.log (2:ℂ)=(Real.log 2:ℂ):=(Complex.ofReal_log (by norm_num:0≤(2:ℝ))).symm
  rw [Hlog,Complex.ofReal_re] at H
  have E:Real.log ((2:ℝ)^((3:ℝ)/4)*Real.pi^((3:ℝ)/2)*Real.exp (9/2*(deriv riemannZeta (-1)).re)/(Real.Gamma (1/4))^2)=
      3/4*Real.log 2+3/2*Real.log Real.pi+9/2*(deriv riemannZeta (-1)).re-2*Real.log (Real.Gamma (1/4)):=by
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_exp,
      Real.log_mul (by positivity) (by positivity),Real.log_rpow (by norm_num:0<(2:ℝ)),Real.log_rpow Real.pi_pos,Real.log_pow]
    ring
  apply Real.log_injOn_pos hT hR
  rw [E]
  norm_num [one_div] at H ⊢
  linarith only [H]

#print axioms zeta_derivative_neg_one_real
#print axioms C0_closed
end HilbertClosedConstantC0
