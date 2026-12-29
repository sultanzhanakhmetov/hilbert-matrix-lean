import Hilbert18PhaseLogTwo
import HilbertAmplitudeEquality
import Hilbert18DeterminantUniform
open Filter Set Complex MeasureTheory
open scoped Topology
namespace Hilbert18ExplicitPhase
open Hilbert18PhaseGammaRatio Hilbert18PhaseLogTwo Hilbert18PhaseKernel
set_option maxHeartbeats 1500000

noncomputable def ei (t:ℝ):ℂ:=exp ((t:ℂ)*I)

theorem ei_add (x y:ℝ):ei (x+y)=ei x*ei y:=by unfold ei;rw [ofReal_add,add_mul,exp_add]
theorem ei_sub (x y:ℝ):ei (x-y)=ei x/ei y:=by unfold ei;rw [ofReal_sub,sub_mul,exp_sub]
theorem ei_nonzero (x:ℝ):ei x≠0:=exp_ne_zero _
theorem unit_ei (x:ℝ):unit (ei x)=ei x:=by unfold unit ei;rw [norm_exp_ofReal_mul_I,ofReal_one,div_one]
theorem unit_arg (z:ℂ) (hz:z≠0):unit z=ei z.arg:=by
  unfold unit ei
  exact (div_eq_iff (by exact_mod_cast norm_ne_zero_iff.mpr hz)).mpr (by rw [mul_comm, norm_mul_exp_arg_mul_I])

theorem rec_phase (u a:ℝ) (hu:0<u):
    ei (Hilbert18Statement.gammaPhase (u+1) a)=ei (Real.arctan (a/u))*ei (Hilbert18Statement.gammaPhase u a) := by
  have hz:((u:ℂ)+(a:ℂ)*I)≠0:=by intro h;have H:=congrArg Complex.re h;simp at H;linarith
  have H:=congrArg unit (Gamma_add_one _ hz)
  rw [unit_mul,unit_line u a hu,unit_gamma u a hu] at H
  rw [show (u:ℂ)+(a:ℂ)*I+1=(((u+1:ℝ):ℂ)+(a:ℂ)*I) by push_cast;ring,unit_gamma (u+1) a (by linarith)] at H
  exact H

noncomputable def ref (a:ℝ):ℝ:=3*a*Real.log 2+Hilbert18Statement.gammaPhase 1 a-2*Hilbert18Statement.gammaPhase (1/2) a

theorem theta_ref_phase (a:ℝ):ei (HilbertStatement.thetaRef a)=ei (ref a) := by
  have Hlog:=phase_scale_identity a
  have Hker:ei (∫ t in Ioi (0:ℝ),kernel a t)=ei (Hilbert18Statement.gammaPhase 1 a-Hilbert18Statement.gammaPhase (3/2) a):=integral_phase_exponential a
  have Hg := unit_gamma (1/2) a (by norm_num)
  have Harg := unit_arg (Gamma (1/2+(a:ℂ)*I)) (Gamma_ne_zero_of_re_pos (by norm_num))
  norm_num [ofReal_div] at Hg
  have Harg':ei (Gamma (1/2+(a:ℂ)*I)).arg=ei (Hilbert18Statement.gammaPhase (1/2) a):=Harg.symm.trans Hg
  have Hrec:=rec_phase (1/2) a (by norm_num)
  norm_num at Hrec
  have Hrec':ei (Hilbert18Statement.gammaPhase (3/2) a)=ei (Real.arctan (2*a))*ei (Hilbert18Statement.gammaPhase (1/2) a):=by simpa [div_eq_mul_inv,mul_comm] using Hrec
  unfold HilbertStatement.thetaRef ref
  rw [Hlog,ei_add,ei_add,ei_sub,Harg',ei_add,Hker,ei_sub,Hrec']
  have H4:Real.log 4=2*Real.log 2:=by rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)];ring
  rw [H4,show a*(2*Real.log 2)=2*a*Real.log 2 by ring]
  rw [show 3*a*Real.log 2=2*a*Real.log 2+a*Real.log 2 by ring,ei_sub,ei_add,ei_add,show 2*Hilbert18Statement.gammaPhase (1/2) a=Hilbert18Statement.gammaPhase (1/2) a+Hilbert18Statement.gammaPhase (1/2) a by ring,ei_add]
  field_simp [ei_nonzero]
  <;> ring

theorem unit_gamma_ia (a:ℝ) (ha:0<a):
    unit (Gamma ((a:ℂ)*I))=ei (Hilbert18Statement.gammaPhase 1 a-Real.pi/2) := by
  have hne:(a:ℂ)*I≠0:=mul_ne_zero (by exact_mod_cast ha.ne') I_ne_zero
  have H:=congrArg unit (Gamma_add_one ((a:ℂ)*I) hne)
  rw [show (a:ℂ)*I+1=((1:ℝ):ℂ)+(a:ℂ)*I by norm_num;ring,unit_gamma 1 a (by norm_num),unit_mul,unit_mul,unit_pos a ha] at H
  have HI:unit I=I:=by simp [unit]
  rw [HI,one_mul] at H
  have Hpi:ei (Real.pi/2)=I:=by unfold ei;rw [exp_mul_I,← ofReal_cos,← ofReal_sin];simp
  rw [ei_sub,Hpi]
  apply (eq_div_iff I_ne_zero).mpr
  rw [mul_comm,← H]
  rfl

theorem Aref_pos (a:ℝ) (ha:0<a):0<HilbertStatement.Aref a (Real.cosh (Real.pi*a)):=by
  have Ht:0<HilbertStatement.tanh (Real.pi*a):=div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
  unfold HilbertStatement.Aref
  positivity

theorem complexAmplitude_phase (α a:ℝ) (hα:1/2≤α) (ha:0<a):
    unit (HilbertStatement.complexAmplitude α a (Real.cosh (Real.pi*a)))=ei (Hilbert18Statement.theta α a) := by
  have hr:=Aref_pos a ha
  have hα0:0<α:=by linarith
  have Hα:unit (Gamma (α:ℂ))=1:=by rw [Gamma_ofReal,unit_pos _ (Real.Gamma_pos_of_pos hα0)]
  have Hπ:unit ((Real.sqrt Real.pi:ℝ):ℂ)=1:=unit_pos _ (by positivity)
  unfold HilbertStatement.complexAmplitude Hilbert18Statement.theta
  dsimp only
  simp only [unit_div,unit_mul,unit_pos _ hr,unit_pos _ (Real.exp_pos _),Hα,Hπ]
  change 1*unit (ei (HilbertStatement.thetaRef a))*1*(1*unit (Gamma ((a:ℂ)*I)))/(1*unit (Gamma (((α-1/2:ℝ):ℂ)+(a:ℂ)*I)))=_
  rw [unit_ei,theta_ref_phase,unit_gamma_ia a ha]
  rcases eq_or_lt_of_le hα with h|h
  · subst α
    simp only [sub_self,if_true,ofReal_zero,zero_add,one_mul,mul_one]
    have Hne:ei (Hilbert18Statement.gammaPhase 1 a-Real.pi/2)≠0:=ei_nonzero _
    rw [unit_gamma_ia a ha,mul_div_cancel_right₀ _ Hne]
    rfl
  · rw [if_neg (sub_ne_zero.mpr h.ne'),unit_gamma _ a (by linarith)]
    simp only [one_mul,mul_one]
    change ei (ref a)*ei (Hilbert18Statement.gammaPhase 1 a-Real.pi/2)/ei (Hilbert18Statement.gammaPhase (α-1/2) a)=_
    rw [← ei_add,← ei_sub]
    congr 1
    unfold ref
    ring

#print axioms ei_add
#print axioms ei_sub
#print axioms ei_nonzero
#print axioms unit_ei
#print axioms unit_arg
#print axioms rec_phase
#print axioms theta_ref_phase
#print axioms unit_gamma_ia
#print axioms Aref_pos
#print axioms complexAmplitude_phase
end Hilbert18ExplicitPhase
