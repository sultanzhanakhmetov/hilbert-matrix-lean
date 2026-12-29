import Hilbert18AmplitudeScalarQuad
import Hilbert18CriticalData
import Hilbert18PhaseTaylor
open Complex Set Filter
open scoped ComplexConjugate Topology
namespace Hilbert18AmplitudeElementary
open Hilbert18AmplitudeScalarQuad Hilbert18AmplitudeContinuous HilbertCriticalRegularAmplitude HilbertCriticalHalfWave Hilbert18GammaPhase Hilbert18PhaseTaylor PositiveHilbertFactor HilbertBelowKernelRegular
set_option maxHeartbeats 850000

theorem gamma_line_analytic (u k t:ℝ)(hu:0<u):
    AnalyticAt ℝ (fun a:ℝ=>Gamma ((u:ℂ)+((k*a:ℝ):ℂ)*I)) t:=by
  let z:=fun a:ℝ=>(u:ℂ)+((k*a:ℝ):ℂ)*I
  have HZ:AnalyticAt ℝ z t:=by
    have H:AnalyticAt ℝ (fun x:ℝ=>(x:ℂ)) (k*t):=Complex.ofRealCLM.analyticAt _
    exact analyticAt_const.add ((H.comp (analyticAt_const.mul analyticAt_id)).mul analyticAt_const)
  have HG:=gamma_analytic (z t) (by simpa [z] using hu)
  exact (HG.restrictScalars (𝕜:=ℝ)).comp HZ

theorem norm_analytic {f:ℝ→ℂ}{t:ℝ}(hf:AnalyticAt ℝ f t)(hn:f t≠0):
    AnalyticAt ℝ (fun x=>‖f x‖) t:=by
  have HR:AnalyticAt ℝ (fun x=>(f x).re) t:=(Complex.reCLM.analyticAt _).comp hf
  have HI:AnalyticAt ℝ (fun x=>(f x).im) t:=(Complex.imCLM.analyticAt _).comp hf
  have HA:AnalyticAt ℝ (fun x=>(f x).re^2+(f x).im^2) t:=(HR.pow 2).add (HI.pow 2)
  have hpos:0<(f t).re^2+(f t).im^2:=by simpa [normSq_apply,pow_two] using (normSq_pos.mpr hn)
  have HL:AnalyticAt ℝ (fun x=>Real.log ((f x).re^2+(f x).im^2)/2) t:=(HA.log hpos).div analyticAt_const (by norm_num : (2:ℝ)≠0)
  have HE:AnalyticAt ℝ (fun x=>Real.exp (Real.log ((f x).re^2+(f x).im^2)/2)) t:=analyticAt_rexp.comp HL
  apply HE.congr
  filter_upwards [HA.continuousAt.eventually (lt_mem_nhds hpos)] with x hx
  change 0<(f x).re^2+(f x).im^2 at hx
  rw [norm_def,normSq_apply,show (f x).re*(f x).re+(f x).im*(f x).im=(f x).re^2+(f x).im^2 by ring,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx]
  congr 1 <;> ring

theorem A_analytic (α t:ℝ)(hα:1/2<α):AnalyticAt ℝ (HilbertCriticalRegularAmplitude.A α) t:=by
  unfold HilbertCriticalRegularAmplitude.A
  have H1:=gamma_line_analytic 1 2 t (by norm_num)
  have H2:=gamma_line_analytic (1/2) 1 t (by norm_num)
  have H3:=gamma_line_analytic (α-1/2) 1 t (by linarith)
  simp only [ofReal_one,one_mul] at H1 H2 H3
  norm_num at H2
  exact (analyticAt_const.mul H1).div ((H2.pow 2).mul H3)
    (mul_ne_zero (pow_ne_zero _ (Gamma_ne_zero_of_re_pos (by norm_num))) (Gamma_ne_zero_of_re_pos (by simp;linarith)))

theorem A_conj (α a:ℝ):HilbertCriticalRegularAmplitude.A α (-a)=conj (HilbertCriticalRegularAmplitude.A α a):=by
  unfold HilbertCriticalRegularAmplitude.A
  simp only [map_div₀,map_mul,map_pow,map_one,map_ofNat,← Gamma_conj,map_add,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  push_cast
  ring_nf

theorem Bh_analytic (t:ℝ):AnalyticAt ℝ Bh t:=by
  unfold Bh
  have H:AnalyticAt ℝ (fun a:ℝ=>((a*Real.log 4:ℝ):ℂ)*I) t:=by
    have Hcast:AnalyticAt ℝ (fun x:ℝ=>(x:ℂ)) t:=Complex.ofRealCLM.analyticAt t
    have H2:AnalyticAt ℝ (fun a:ℝ=> (a:ℂ)*(Real.log 4:ℂ)*I) t:=(Hcast.mul analyticAt_const).mul analyticAt_const
    simpa [Complex.ofReal_mul] using H2
  have HG:=gamma_line_analytic (1/2) 1 t (by norm_num)
  norm_num at HG
  have HE:AnalyticAt ℂ Complex.exp (((t*Real.log 4:ℝ):ℂ)*I):=analyticAt_cexp
  let g:ℝ→ℂ:=fun a=>((a*Real.log 4:ℝ):ℂ)*I
  have Hg:AnalyticAt ℝ g t:=H
  have Hexp:AnalyticAt ℝ Complex.exp (g t):=HE.restrictScalars (𝕜:=ℝ)
  have HE1:AnalyticAt ℝ (fun a:ℝ=>Complex.exp (((a*Real.log 4:ℝ):ℂ)*I)) t:=Hexp.comp Hg
  have HE2:AnalyticAt ℝ (fun a:ℝ=>2*Gamma ((1/2:ℂ)+(a:ℂ)*I)) t:=analyticAt_const.mul HG
  exact HE1.div HE2 (mul_ne_zero (by norm_num) (Gamma_ne_zero_of_re_pos (by norm_num)))

theorem Bh_conj (a:ℝ):Bh (-a)=conj (Bh a):=by
  unfold Bh
  simp only [map_div₀,map_mul,map_one,map_ofNat,← Gamma_conj,← Complex.exp_conj,map_add,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,map_ofNat]
  push_cast
  ring_nf

theorem regularB_analytic (α t:ℝ)(hα:1/2≤α):AnalyticAt ℝ (regularB α) t:=by
  rcases eq_or_lt_of_le hα with h|h
  · subst α
    have Hnz:Bh t≠0:=by unfold Bh;exact div_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (by norm_num) (Gamma_ne_zero_of_re_pos (by norm_num)))
    have E:regularB (1/2)=fun x=>‖Bh x‖:=by funext x;simp [regularB]
    rw [E]
    exact norm_analytic (Bh_analytic t) Hnz
  · have Hnz:HilbertCriticalRegularAmplitude.A α t≠0:=by
      unfold HilbertCriticalRegularAmplitude.A
      exact div_ne_zero (mul_ne_zero (Gamma_ne_zero_of_re_pos (by simp;linarith)) (Gamma_ne_zero_of_re_pos (by norm_num))) (mul_ne_zero (pow_ne_zero _ (Gamma_ne_zero_of_re_pos (by norm_num))) (Gamma_ne_zero_of_re_pos (by simp;linarith)))
    have H:AnalyticAt ℝ (fun x=>‖HilbertCriticalRegularAmplitude.A α x‖/2) t:=(norm_analytic (A_analytic α t h) Hnz).div analyticAt_const (by norm_num : (2:ℝ)≠0)
    have E:regularB α=fun x=>‖HilbertCriticalRegularAmplitude.A α x‖/2:=by funext x;rw [regularB,if_neg h.ne']
    rw [E]
    exact H

theorem regularB_even (α a:ℝ):regularB α (-a)=regularB α a:=by
  unfold regularB
  split_ifs <;> simp only [Bh_conj,A_conj,Complex.norm_conj]

theorem sd_eq (t:ℝ):sd t=c*dslope Real.sinh 0 (c*t):=by
  by_cases h:t=0
  · subst t
    simp [sd,dslope_same,(Real.hasDerivAt_sinh 0).deriv]
  · rw [sd,if_neg h,dslope_of_ne _ (mul_ne_zero (by unfold c;positivity) h),slope_def_field,Real.sinh_zero,sub_zero,sub_zero]
    field_simp [h,show c≠0 by unfold c;positivity]

theorem sd_analytic (t:ℝ):AnalyticAt ℝ sd t:=by
  have E:sd=fun x=>c*dslope Real.sinh 0 (c*x):=funext sd_eq
  rw [E]
  exact analyticAt_const.mul ((sinh_slope_analytic _).comp (analyticAt_const.mul analyticAt_id))

theorem hxdiag_analytic (a:ℝ):AnalyticAt ℝ (fun x=>hX x x) a:=by
  have E:(fun x=>hX x x)=fun x=>2*(x^2+1/4)*sd (2*x)*sd 0/Real.cosh (Real.pi*x):=by
    funext x
    unfold hX
    rw [sub_self,show x+x=2*x by ring]
  rw [E]
  have Hsd:AnalyticAt ℝ (fun x=>sd (2*x)) a:=(sd_analytic _).comp (by fun_prop)
  have Hcos:AnalyticAt ℝ (fun x=>Real.cosh (Real.pi*x)) a:=Real.analyticAt_cosh.comp (by fun_prop)
  exact (((by fun_prop : AnalyticAt ℝ (fun x:ℝ=>2*(x^2+1/4)) a).mul Hsd).mul analyticAt_const).div Hcos (Real.cosh_pos _).ne'

theorem hxdiag_even(a:ℝ):hX (-a) (-a)=hX a a:=by
  unfold hX
  have sdneg (x:ℝ):sd (-x)=sd x:=by unfold sd;by_cases h:x=0 <;> simp [h,Real.sinh_neg]
  rw [neg_sq,sub_self,sub_self,← neg_add,sdneg,show Real.pi*(-a)= -(Real.pi*a) by ring,Real.cosh_neg]

#print axioms gamma_line_analytic
#print axioms norm_analytic
#print axioms A_analytic
#print axioms A_conj
#print axioms Bh_analytic
#print axioms Bh_conj
#print axioms regularB_analytic
#print axioms regularB_even
#print axioms sd_eq
#print axioms sd_analytic
#print axioms hxdiag_analytic
#print axioms hxdiag_even
end Hilbert18AmplitudeElementary
