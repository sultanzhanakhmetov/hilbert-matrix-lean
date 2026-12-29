import HilbertBelowConstantSplit
import HilbertBelowCentered
open Set Filter MeasureTheory
open scoped Topology
namespace HilbertBelowCoefficient
open HilbertBelowConstantSplit HilbertBelowSplitIntegrability HilbertBelowKernelSplit HilbertBelowScalarIntegrals HilbertBelowLinearU HilbertBelowMain HilbertBelowAbelNormalized HilbertBelowAbelLimit HilbertBelowLinearTrace HilbertBelowOffDiagonalMoment HilbertBelowKernel HilbertBelowSymbol HilbertBelowSymbolDerivative
set_option maxHeartbeats 1500000

noncomputable def hzero (d:ℝ):ℝ:=(1-Real.cos (Real.pi*d))/(4*d^2)
noncomputable def LstarD (d:ℝ):ℝ:=v0D d*(Real.log 4+Real.eulerMascheroniConstant)+
  (∫ t in Ioi (0:ℝ),regD d t)+Real.log (hzero d)/4+QD d

noncomputable def Hminus (d p:ℝ):ℝ:=Real.exp (∫ t in Ioi (0:ℝ),vD d t*Real.exp (-p*t))

noncomputable def Cexplicit (d α:ℝ):ℝ:=
   (1/2+d)*4^(d-1/2)/Real.Gamma (1/2+d)*
    (Real.Gamma α*Real.Gamma d/(Real.Gamma (1/2)*Real.Gamma (α-1/2+d)))*
    Real.exp (LstarD d+JD d (α-1/2))*Hminus d (1/2)/Hminus d d

theorem hzero_pos (d:ℝ) (hd:0<d) (hd1:d<1):0<hzero d:=by
  unfold hzero
  exact div_pos (sub_pos.mpr (cos_pi_lt_one d hd hd1)) (by positivity)

theorem log_g0 (d:ℝ) (hd:0<d) (hd1:d<1):
    HilbertBelowSymbol.f (Real.cos (Real.pi*d)) 0/4=Real.log (hzero d)/4+(1/2)*Real.log (2*d):=by
  unfold HilbertBelowSymbol.f HilbertBelowSymbol.g
  simp only [mul_zero,Real.cosh_zero,div_one]
  have hp:=sub_pos.mpr (cos_pi_lt_one d hd hd1)
  have H:=hzero_pos d hd hd1
  have E:1-Real.cos (Real.pi*d)=hzero d*(2*d)^2:=by unfold hzero;field_simp [hd.ne'];ring
  rw [E,Real.log_mul H.ne' (by positivity),Real.log_pow]
  ring

theorem cross_eq (d:ℝ) (hd:0<d) (hd1:d<1):
    Real.exp (cross d)=Hminus d (1/2)/Hminus d d:=by
  have H (p:ℝ) (hp:0<p):IntegrableOn (fun t=>vD d t*Real.exp (-p*t)) (Ioi 0):=by
    have HI:=(vD_integrable d hd hd1).abs
    apply HI.mono' ((vD_measurable d).mul (by fun_prop)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht':0<t:=ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
  have E:(fun t=>t*vD d t*u d t)=ᵐ[volume.restrict (Ioi 0)] fun t=>vD d t*Real.exp (-t/2)-vD d t*Real.exp (-d*t):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:0<t:=ht
    unfold u TraceGammaIntegral.frullani
    rw [show -(1/2:ℝ)*t= -t/2 by ring]
    field_simp [hp.ne']
    <;> ring
  unfold cross Hminus
  rw [integral_congr_ae E,show (fun t:ℝ=>vD d t*Real.exp (-t/2)-vD d t*Real.exp (-d*t))=
      (fun t=>vD d t*Real.exp (-(1/2:ℝ)*t)-vD d t*Real.exp (-d*t)) by funext t;congr 3 <;> ring,
    integral_sub (H (1/2) (by norm_num)) (H d hd),Real.exp_sub]
  
theorem scalar_log (d:ℝ) (hd:0<d):
    (1/2:ℝ)*Real.log (2*d)+(1/2)*Real.log ((1/2+d)^2/(2*d))=Real.log (1/2+d):=by
  rw [← mul_add,← Real.log_mul (by positivity) (by positivity),show 2*d*((1/2+d)^2/(2*d))=(1/2+d)^2 by field_simp [hd.ne'],Real.log_pow]
  ring

theorem C_eq_explicit (d α:ℝ) (hd:0<d) (hd1:d<1) (hα:1/2≤α):
    C d α=Cexplicit d α:=by
  have Hlinear:=regularized_u d hd
  have hαp:0<α:=by linarith
  have hb:0≤α-1/2:=by linarith
  have HJ:=J_split d (α-1/2) hd hd1 hb
  have HQ:=Q_split d hd hd1
  have HR:=reg_split d hd hd1
  have Hf:=log_g0 d hd hd1
  have Hsc:=scalar_log d hd
  have HG:0<Real.Gamma (1/2+d):=Real.Gamma_pos_of_pos (by positivity)
  have Hratio:0<Real.Gamma α*Real.Gamma d/(Real.Gamma (1/2)*Real.Gamma (α-1/2+d)):=by
    exact div_pos (mul_pos (Real.Gamma_pos_of_pos hαp) (Real.Gamma_pos_of_pos hd))
      (mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by linarith)))
  have EE:L d+J d (α-1/2)+Qw d=
    (Real.log (1/2+d)+(d-1/2)*Real.log 4-Real.log (Real.Gamma (1/2+d)))+
    Real.log (Real.Gamma α*Real.Gamma d/(Real.Gamma (1/2)*Real.Gamma (α-1/2+d)))+
    (LstarD d+JD d (α-1/2))+cross d:=by
    unfold L LstarD
    rw [HJ,HQ,HR,Hf,v0_split]
    have E:1/2+(α-1/2)=α:=by ring
    rw [E,show d+(α-1/2)=α-1/2+d by ring]
    dsimp [v0D]
    linear_combination Hlinear+Hsc
  unfold C Cexplicit
  rw [EE,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_sub,Real.exp_add,Real.exp_log (by positivity : 0<(1/2+d)),
    Real.exp_log HG,Real.exp_log Hratio,show (d-1/2)*Real.log 4=Real.log 4*(d-1/2) by ring,← Real.rpow_def_of_pos (by norm_num:0<(4:ℝ)),cross_eq d hd hd1]
  ring

#print axioms hzero_pos
#print axioms log_g0
#print axioms cross_eq
#print axioms scalar_log
#print axioms C_eq_explicit
end HilbertBelowCoefficient
