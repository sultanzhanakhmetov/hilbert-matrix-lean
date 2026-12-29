import HilbertGapMellinIdentity
import HilbertClosedConstantC0
open Complex Set Filter MeasureTheory
open scoped Topology
namespace HilbertGapConstantFinal
open HilbertGapMellinIdentity HilbertGapMellinAnalytic HilbertGapKernel HilbertGapKernelBounds HilbertClosedConstantFinal HilbertClosedConstantC0 HilbertHurwitzAtZero HilbertZetaPoleCleared HilbertCriticalConstants
set_option maxHeartbeats 1600000

noncomputable def logGap :ℝ:=
  (1/4)*Real.log (Real.pi^2/2)-Real.eulerMascheroniConstant/2-
    (1/8)*(∫ t in Ioi (0:ℝ),Real.log t*deriv (fun x=>T x^2) t)
noncomputable def Cgap :ℝ:=Real.exp logGap

theorem logGamma_quarter : Real.log (Real.Gamma (1/4))-Real.log (Real.Gamma (3/4))=
    2*Real.log (Real.Gamma (1/4))-Real.log Real.pi-Real.log 2/2:=by
  linarith only [gamma_quarter_logs]

theorem gE_derivative :
    HasDerivAt gE (- (Real.eulerMascheroniConstant:ℂ)-6*deriv riemannZeta (-1)
      -(23/12:ℂ)*(Real.log 2:ℂ)+(Real.log (Real.Gamma (1/4)):ℂ)-(Real.log (Real.Gamma (3/4)):ℂ)) 0:=by
  have H2:HasDerivAt (fun z:ℂ=>(2:ℂ)^(-z)) (-(Real.log 2:ℂ)) 0:=by
    have Hneg:HasDerivAt (fun z:ℂ=>-z) (-1) 0:=by simpa [id] using (hasDerivAt_id (0:ℂ)).neg
    have HP:HasDerivAt (fun z:ℂ=>(2:ℂ)^z) (Real.log 2:ℂ) ((fun z:ℂ=>-z) 0):=by
      simpa [← Complex.ofReal_log (by norm_num:0≤(2:ℝ))] using (hasStrictDerivAt_const_cpow (x:=(2:ℂ)) (y:=(0:ℂ)) (Or.inl (by norm_num))).hasDerivAt
    simpa [Function.comp_def] using HP.comp 0 Hneg
  have H4:HasDerivAt (fun z:ℂ=>(4:ℂ)^(-z)) (-(Real.log 4:ℂ)) 0:=by
    have Hneg:HasDerivAt (fun z:ℂ=>-z) (-1) 0:=by simpa [id] using (hasDerivAt_id (0:ℂ)).neg
    have HP:HasDerivAt (fun z:ℂ=>(4:ℂ)^z) (Real.log 4:ℂ) ((fun z:ℂ=>-z) 0):=by
      simpa [← Complex.ofReal_log (by norm_num:0≤(4:ℝ))] using (hasStrictDerivAt_const_cpow (x:=(4:ℂ)) (y:=(0:ℂ)) (Or.inl (by norm_num))).hasDerivAt
    simpa [Function.comp_def] using HP.comp 0 Hneg
  have Hzm:DifferentiableAt ℂ riemannZeta (-1):=differentiableAt_riemannZeta (by norm_num)
  have Hzm':HasDerivAt (fun z:ℂ=>riemannZeta (z-1)) (deriv riemannZeta (-1)) 0:=by
    have H0:HasDerivAt riemannZeta (deriv riemannZeta (-1)) ((0:ℂ)-1):=by simpa using Hzm.hasDerivAt
    simpa [Function.comp_def] using H0.comp 0 ((hasDerivAt_id (0:ℂ)).sub_const 1)
  have HA:=(((H2.const_mul 3).const_sub 1).sub (H4.const_mul 4)).mul Hzm'
  have HB:=H4.mul ((hurwitz_derivative_zero (1/4) (by norm_num) (by norm_num)).sub (hurwitz_derivative_zero (3/4) (by norm_num) (by norm_num)))
  have HG:HasDerivAt (fun s:ℂ=>Gamma (s+1)) (-(Real.eulerMascheroniConstant:ℂ)) 0:=by
    have H:HasDerivAt (fun s:ℂ=>s+1) 1 0:=by simpa [id] using (hasDerivAt_id (0:ℂ)).add_const 1
    have HG:HasDerivAt Gamma (-(Real.eulerMascheroniConstant:ℂ)) ((fun s:ℂ=>s+1) 0):=by simpa using Complex.hasDerivAt_Gamma_one
    simpa [Function.comp_def] using HG.comp 0 H
  have H:=HG.mul (HA.add HB)
  unfold gE
  convert H using 1
  have Hq10:=hurwitz_value_zero (1/4) (by norm_num) (by norm_num)
  have Hq30:=hurwitz_value_zero (3/4) (by norm_num) (by norm_num)
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,cpow_zero,neg_zero,zero_sub,zero_add,Gamma_one,zeta_neg_one,Hq10,Hq30]
  norm_num
  have H4log:Real.log 4=2*Real.log 2:=by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  have HL4:Complex.log (4:ℂ)=(Real.log 4:ℂ):=(Complex.ofReal_log (by norm_num:0≤(4:ℝ))).symm
  have HL2:Complex.log (2:ℂ)=(Real.log 2:ℂ):=(Complex.ofReal_log (by norm_num:0≤(2:ℝ))).symm
  rw [HL4,H4log,HL2]
  push_cast
  ring

theorem gap_derivative_value :
    (∫ t in Ioi (0:ℝ),Real.log t*D t)=
      -Real.eulerMascheroniConstant-6*(deriv riemannZeta (-1)).re-(23/12)*Real.log 2+
        Real.log (Real.Gamma (1/4))-Real.log (Real.Gamma (3/4)):=by
  have E:GM=ᶠ[𝓝 (0:ℂ)]gE:=by
    have H1:∀ᶠ z:ℂ in 𝓝 (0:ℂ),-1<z.re:=isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds (by norm_num)
    filter_upwards [H1,isOpen_ne.mem_nhds (by norm_num:(0:ℂ)≠1),isOpen_ne.mem_nhds (by norm_num:(0:ℂ)≠2)] with z hz h1 h2
    exact GM_eq z hz h1 h2
  have HH:=GM_derivative_zero.unique (gE_derivative.congr_of_eventuallyEq E)
  have H:=congrArg Complex.re HH
  have HL2:Complex.log (2:ℂ)=(Real.log 2:ℂ):=(Complex.ofReal_log (by norm_num:0≤(2:ℝ))).symm
  have HH2: ((- (Real.eulerMascheroniConstant:ℂ)-6*deriv riemannZeta (-1)-(23/12:ℂ)*(Real.log 2:ℂ)+(Real.log (Real.Gamma (1/4)):ℂ)-(Real.log (Real.Gamma (3/4)):ℂ)).re) = -Real.eulerMascheroniConstant-6*(deriv riemannZeta (-1)).re-(23/12)*Real.log 2+Real.log (Real.Gamma (1/4))-Real.log (Real.Gamma (3/4)) :=by
    simp only [Complex.neg_re,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    norm_num
  change ((∫ t in Ioi (0:ℝ),Real.log t*D t:ℝ):ℂ).re = _ at H
  rw [Complex.ofReal_re,HH2] at H
  exact H

theorem T_sq_deriv (t:ℝ):deriv (fun x=>T x^2) t=4*D t:=by
  have H:= (D_deriv t).const_mul (4:ℝ)
  have E:(fun x:ℝ=>4*V x)=(fun x=>T x^2):=by funext x;unfold V;ring
  rw [E] at H
  exact H.deriv

theorem logGap_closed :
    logGap=3*(deriv riemannZeta (-1)).re+(23/24)*Real.log 2+Real.log Real.pi-Real.log (Real.Gamma (1/4)):=by
  unfold logGap
  simp_rw [T_sq_deriv,show ∀ t:ℝ,Real.log t*(4*D t)=4*(Real.log t*D t) by intro t;ring]
  rw [integral_const_mul,gap_derivative_value]
  have Hlog:Real.log (Real.pi^2/2)=2*Real.log Real.pi-Real.log 2:=by
    rw [Real.log_div (by positivity) (by norm_num),Real.log_pow];norm_num
  rw [Hlog]
  linarith only [logGamma_quarter]

theorem Cgap_closed :
    Cgap=(2:ℝ)^((23:ℝ)/24)*Real.pi*Real.exp (3*(deriv riemannZeta (-1)).re)/(Real.Gamma (1/4)):=by
  have hΓ:0<Real.Gamma (1/4):=Real.Gamma_pos_of_pos (by norm_num)
  have H:0<Cgap:=Real.exp_pos _
  have H2:0<(2:ℝ)^((23:ℝ)/24)*Real.pi*Real.exp (3*(deriv riemannZeta (-1)).re)/(Real.Gamma (1/4)):=by positivity
  apply Real.log_injOn_pos H H2
  rw [Cgap,Real.log_exp,logGap_closed]
  have E:Real.log ((2:ℝ)^((23:ℝ)/24)*Real.pi*Real.exp (3*(deriv riemannZeta (-1)).re)/(Real.Gamma (1/4)))=
     3*(deriv riemannZeta (-1)).re+(23/24)*Real.log 2+Real.log Real.pi-Real.log (Real.Gamma (1/4)):=by
    rw [Real.log_div (by positivity) hΓ.ne',Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_exp,Real.log_mul (by positivity) Real.pi_ne_zero,Real.log_rpow (by norm_num:0<(2:ℝ))]
    ring
  exact E.symm

theorem ratio_closed :
    (Tcrit 0/Real.sqrt Real.pi)/Cgap=(2:ℝ)^(-(5:ℝ)/24)*Real.sqrt Real.pi*
      Real.exp (3/2*(deriv riemannZeta (-1)).re)/(Real.Gamma (1/4)):=by
  rw [C0_closed,Cgap_closed]
  have hΓ:0<Real.Gamma (1/4):=Real.Gamma_pos_of_pos (by norm_num)
  have hp:0<Real.pi:=Real.pi_pos
  have H2:(2:ℝ)^((3:ℝ)/4)/(2:ℝ)^((23:ℝ)/24)=(2:ℝ)^(-(5:ℝ)/24):=by
    rw [← Real.rpow_sub (by norm_num:0<(2:ℝ))];congr 1;ring
  have Hπ:Real.pi^((3:ℝ)/2)/Real.pi=Real.sqrt Real.pi:=by
    calc
      _ = Real.pi^((3:ℝ)/2)/Real.pi^(1:ℝ):=by rw [Real.rpow_one]
      _ = _ :=by rw [← Real.rpow_sub hp,Real.sqrt_eq_rpow];congr 1;ring
  have He:Real.exp (9/2*(deriv riemannZeta (-1)).re)/Real.exp (3*(deriv riemannZeta (-1)).re)
      =Real.exp (3/2*(deriv riemannZeta (-1)).re):=by rw [← Real.exp_sub];congr 1;ring
  have E:((2:ℝ)^((3:ℝ)/4)*Real.pi^((3:ℝ)/2)*Real.exp (9/2*(deriv riemannZeta (-1)).re)/(Real.Gamma (1/4))^2)/
    ((2:ℝ)^((23:ℝ)/24)*Real.pi*Real.exp (3*(deriv riemannZeta (-1)).re)/(Real.Gamma (1/4)))=
    ((2:ℝ)^((3:ℝ)/4)/(2:ℝ)^((23:ℝ)/24))*(Real.pi^((3:ℝ)/2)/Real.pi)*
    (Real.exp (9/2*(deriv riemannZeta (-1)).re)/Real.exp (3*(deriv riemannZeta (-1)).re))/(Real.Gamma (1/4)):=by
      field_simp [hΓ.ne',hp.ne',Real.exp_ne_zero,Real.rpow_pos_of_pos (by norm_num:0<(2:ℝ)) _ |>.ne']
      <;> ring
  rw [E,H2,Hπ,He]

#print axioms logGamma_quarter
#print axioms gE_derivative
#print axioms gap_derivative_value
#print axioms T_sq_deriv
#print axioms logGap_closed
#print axioms Cgap_closed
#print axioms ratio_closed
end HilbertGapConstantFinal
