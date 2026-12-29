import HilbertCriticalConstants
open MeasureTheory Set
namespace HilbertClosedConstantIntegral
open HilbertStatement HilbertCriticalConstants
set_option maxHeartbeats 1000000

noncomputable def aa (t:ℝ):ℝ:=(2*Real.sinh (t/2))⁻¹
noncomputable def bb (t:ℝ):ℝ:=2/(Real.exp (2*t)-1)
noncomputable def zz (t:ℝ):ℝ:=Real.exp (-t/2)
noncomputable def pp (t:ℝ):ℝ:=t*v 0 t
noncomputable def ff (t:ℝ):ℝ:=(aa t+zz t)*pp t+1/2*pp t^2
noncomputable def reg (t:ℝ):ℝ:=(ff t-(if t<1 then 1/8 else 0))/t

theorem pp_eq (t:ℝ) (ht:0<t):pp t=aa t-zz t-bb t:=by
  unfold pp v aa bb zz
  rw [if_neg ht.ne',abs_of_pos ht]
  dsimp only
  rw [zero_mul,Real.cos_zero,mul_one]
  have h1:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have H:Real.exp (-t/2)*Real.exp (-t)=Real.exp (-3*t/2):=by rw [← Real.exp_add];congr 1;ring
  have HA:(2*Real.sinh (t/2))⁻¹=Real.exp (-t/2)/(1-Real.exp (-t)):=by
    have E:2*Real.sinh (t/2)=Real.exp (t/2)*(1-Real.exp (-t)):=by
      rw [Real.sinh_eq,mul_sub,mul_one,← Real.exp_add,show t/2+(-t)= - (t/2) by ring];ring
    rw [E,mul_inv,← Real.exp_neg,div_eq_mul_inv]
    ring
  rw [HA,← H]
  field_simp [ht.ne',h1.ne']
  <;> ring
  
theorem ff_expand (t:ℝ) (ht:0<t):ff t=3/2*aa t^2-aa t*zz t-1/2*zz t^2-2*aa t*bb t+1/2*bb t^2:=by
  unfold ff
  rw [pp_eq t ht]
  ring

theorem reg_eq (t:ℝ) (ht:0<t): reg t=LIntegrand 0 t + v 0 t*Real.exp (-t/2)+1/2*(t*v 0 t^2):=by
  unfold reg ff pp aa zz LIntegrand
  have E:v0 0=1/8:=by norm_num [v0,exponent]
  rw [E]
  split_ifs <;> field_simp [ht.ne'] <;> ring

theorem reg_integrable : IntegrableOn reg (Ioi 0):=by
  have H:IntegrableOn (fun t=>LIntegrand 0 t+v 0 t*Real.exp (-t/2)+1/2*(t*v 0 t^2)) (Ioi 0):=
    ((LIntegrand_integrable 0).add (damping_integrable 0)).add ((Qv_integrable 0).const_mul _)
  apply H.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (reg_eq t ht).symm

theorem C0_log : Real.log (Tcrit 0/Real.sqrt Real.pi)=
    Real.eulerMascheroniConstant/8+(∫ t in Ioi (0:ℝ),reg t)-Real.log Real.pi:=by
  have H:(∫ t in Ioi (0:ℝ),reg t)=
    (∫ t in Ioi (0:ℝ),LIntegrand 0 t)+(∫ t in Ioi (0:ℝ),v 0 t*Real.exp (-t/2))+Qv 0:=by
    rw [integral_congr_ae (show reg=ᵐ[volume.restrict (Ioi 0)]fun t=>LIntegrand 0 t+v 0 t*Real.exp (-t/2)+1/2*(t*v 0 t^2) by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact reg_eq t ht)]
    have H1: IntegrableOn (fun t=>LIntegrand 0 t+v 0 t*Real.exp (-t/2)) (Ioi 0):=(LIntegrand_integrable 0).add (damping_integrable 0)
    have H2: IntegrableOn (fun t:ℝ=>1/2*(t*v 0 t^2)) (Ioi 0):=(Qv_integrable 0).const_mul _
    rw [integral_add H1 H2,integral_add (LIntegrand_integrable 0) (damping_integrable 0),integral_const_mul]
    rfl
  rw [H]
  have hπ:0<Real.pi^2/8:=by positivity
  unfold Tcrit Lcrit
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_exp,
      Real.log_div (by norm_num) (Real.sqrt_pos.mpr hπ).ne',Real.log_sqrt hπ.le,Real.log_sqrt Real.pi_pos.le]
  have HJ:J 0 0=0:=by simp [J]
  have Hlog:Real.log (Real.pi^2/8)=2*Real.log Real.pi-3*Real.log 2:=by
    rw [Real.log_div (by positivity) (by norm_num),Real.log_pow,show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num
  rw [HJ,show v0 0=1/8 by norm_num [v0,exponent],Hlog,Real.log_div (by norm_num: (1:ℝ)≠0) (by norm_num: (2:ℝ)≠0),Real.log_one,show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  unfold LIntegrand
  rw [show v0 0=1/8 by norm_num [v0,exponent]]
  ring

#print axioms pp_eq
#print axioms ff_expand
#print axioms reg_eq
#print axioms reg_integrable
#print axioms C0_log
end HilbertClosedConstantIntegral
