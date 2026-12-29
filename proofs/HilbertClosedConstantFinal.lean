import HilbertClosedMellinContinuation
import HilbertClosedMellinSimplify
open Complex Set Filter
open scoped Topology
namespace HilbertClosedConstantFinal
open HilbertClosedMellinContinuation HilbertClosedMellinSimplify HilbertClosedMellinZetaIdentity HilbertClosedConstantMellinAnalytic HilbertHurwitzAtZero HilbertZetaPoleCleared
set_option maxHeartbeats 1600000

theorem zeta_neg_one : riemannZeta (-1)=-1/12:=by
  have H:=riemannZeta_neg_nat_eq_bernoulli 1
  norm_num [bernoulli] at H
  simpa [neg_div] using H

theorem gamma_quarter_logs :
    Real.log (Real.Gamma (1/4))+Real.log (Real.Gamma (3/4))=
      Real.log Real.pi+Real.log 2/2:=by
  have H:=Real.Gamma_mul_Gamma_add_half (1/4)
  norm_num at H
  rw [Real.Gamma_one_half_eq,← Real.sqrt_eq_rpow] at H
  have Hπ:Real.sqrt Real.pi*Real.sqrt 2*Real.sqrt Real.pi=Real.pi*Real.sqrt 2:=by
    rw [show Real.sqrt Real.pi*Real.sqrt 2*Real.sqrt Real.pi=Real.sqrt Real.pi^2*Real.sqrt 2 by ring,Real.sq_sqrt Real.pi_pos.le]
  rw [Hπ] at H
  rw [← Real.log_mul (Real.Gamma_pos_of_pos (by norm_num:0<(1/4:ℝ))).ne' (Real.Gamma_pos_of_pos (by norm_num:0<(3/4:ℝ))).ne',H,
    Real.log_mul Real.pi_ne_zero (Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne',Real.log_sqrt (by norm_num)]

theorem E2_derivative :
    HasDerivAt E2
      (9/2*deriv riemannZeta (-1)+(3/4:ℂ)*(Real.log 2:ℂ)+(5/2:ℂ)*(Real.log Real.pi:ℂ)-2*(Real.log (Real.Gamma (1/4)):ℂ)) 0:=by
  have Hp:HasDerivAt (fun z:ℂ=>(2:ℂ)^z) (Real.log 2:ℂ) 0:=by
    simpa [← Complex.ofReal_log (by norm_num:0≤(2:ℝ))] using (hasStrictDerivAt_const_cpow (x:=(2:ℂ)) (y:=(0:ℂ)) (Or.inl (by norm_num))).hasDerivAt
  have Hm:HasDerivAt (fun z:ℂ=>(2:ℂ)^(-z)) (-(Real.log 2:ℂ)) 0:=by
    have Hneg:HasDerivAt (fun z:ℂ=> -z) (-1) 0:=by simpa [id] using (hasDerivAt_id (0:ℂ)).neg
    have HP:HasDerivAt (fun z:ℂ=>(2:ℂ)^z) (Real.log 2:ℂ) ((fun z:ℂ=>-z) 0):=by simpa using Hp
    simpa [Function.comp_def] using HP.comp 0 Hneg
  have Hzm:DifferentiableAt ℂ riemannZeta (-1):=differentiableAt_riemannZeta (by norm_num)
  have Hzm':HasDerivAt (fun z:ℂ=>riemannZeta (z-1)) (deriv riemannZeta (-1)) 0:=by
    have H0:HasDerivAt riemannZeta (deriv riemannZeta (-1)) ((0:ℂ)-1):=by simpa using Hzm.hasDerivAt
    simpa [Function.comp_def] using H0.comp 0 ((hasDerivAt_id (0:ℂ)).sub_const 1)
  have Ha:=((Hp.const_sub (7/2:ℂ)).add (Hm.const_mul 2)).mul Hzm'
  have Hb:HasDerivAt (fun z:ℂ=>-1-2*(2:ℂ)^(-z)) (2*(Real.log 2:ℂ)) 0:=by
    convert (Hm.const_mul (2:ℂ)).const_sub (-1) using 1 <;> ring
  have Hc:=Hb.mul riemann_derivative_zero
  have Hq1:=hurwitz_derivative_zero (1/4) (by norm_num) (by norm_num)
  have Hq3:=hurwitz_derivative_zero (3/4) (by norm_num) (by norm_num)
  have Hd:=Hm.mul (Hq1.add (Hq3.const_mul 3))
  have H:=(((Ha.add Hc).sub_const (1/2:ℂ)).add Hd)
  change HasDerivAt (fun z=>(7/2-(2:ℂ)^z+2*(2:ℂ)^(-z))*riemannZeta (z-1)+(-1-2*(2:ℂ)^(-z))*riemannZeta z-1/2+(2:ℂ)^(-z)*(HZ ((1/4:ℝ):UnitAddCircle) z+3*HZ ((3/4:ℝ):UnitAddCircle) z)) _ 0 at H
  unfold E2
  convert H using 1
  have Hq10:=hurwitz_value_zero (1/4) (by norm_num) (by norm_num)
  have Hq30:=hurwitz_value_zero (3/4) (by norm_num) (by norm_num)
  simp only [Pi.add_apply,cpow_zero,neg_zero,zero_sub,riemannZeta_zero,zeta_neg_one,Hq10,Hq30]
  norm_num
  have HL:Real.log (2*Real.pi)=Real.log 2+Real.log Real.pi:=Real.log_mul (by norm_num) Real.pi_ne_zero
  rw [HL]
  have HΓ:=congrArg (fun r:ℝ=>(r:ℂ)) gamma_quarter_logs
  push_cast at HΓ ⊢
  have Hlog2:Complex.log (2:ℂ)=(Real.log 2:ℂ):=(Complex.ofReal_log (by norm_num:0≤(2:ℝ))).symm
  simp only [Hlog2]
  linear_combination -3*HΓ

theorem C0_log_closed :
    (Real.log (HilbertCriticalConstants.Tcrit 0/Real.sqrt Real.pi):ℂ)=
     9/2*deriv riemannZeta (-1)+(3/4:ℂ)*(Real.log 2:ℂ)+(3/2:ℂ)*(Real.log Real.pi:ℂ)-2*(Real.log (Real.Gamma (1/4)):ℂ):=by
  have E:M=ᶠ[𝓝 (0:ℂ)]E2:=by
    have H1:∀ᶠ z:ℂ in 𝓝 (0:ℂ),-1<z.re:=isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds (by norm_num)
    filter_upwards [H1,isOpen_ne.mem_nhds (by norm_num:(0:ℂ)≠1),isOpen_ne.mem_nhds (by norm_num:(0:ℂ)≠2)] with z hz h1 h2
    rw [M_eq_expr z hz h1 h2,Expr_simplify z h2]
  have HD:HasDerivAt M ((Real.log (HilbertCriticalConstants.Tcrit 0/Real.sqrt Real.pi)+Real.log Real.pi:ℝ):ℂ) 0:=normalized_deriv
  have H:=HD.unique (E2_derivative.congr_of_eventuallyEq E)
  push_cast at H
  linear_combination H

#print axioms zeta_neg_one
#print axioms gamma_quarter_logs
#print axioms E2_derivative
#print axioms C0_log_closed
end HilbertClosedConstantFinal
