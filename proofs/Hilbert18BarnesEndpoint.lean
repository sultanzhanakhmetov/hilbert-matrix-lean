import Hilbert18ArticleBarnes
import Mathlib.Analysis.Calculus.Deriv.Slope
open Complex Filter Set
open scoped Topology
namespace Hilbert18BarnesEndpoint
open Hilbert18BarnesComplexCoeff Hilbert18BarnesImaginary Hilbert18BarnesLaurent Hilbert18BarnesCriticalMatch
set_option maxHeartbeats 1300000

theorem pole_joint_limit (α L:ℝ)(hα:1/2<α):
    Tendsto (fun a:ℝ=>(2*Cbarnes α ((a:ℂ)*I)*Complex.exp (((a*L:ℝ):ℂ)*I)).re)
      (𝓝[>] (0:ℝ)) (𝓝 (2*Hilbert18CriticalData.K α*(L+Hilbert18CriticalData.ell α))) :=by
  let k:=Hilbert18CriticalData.K α
  let ell:=Hilbert18CriticalData.ell α
  let f:=fun a:ℝ=>CregB α ((a:ℂ)*I)*Complex.exp (((a*L:ℝ):ℂ)*I)
  have H0:CregB α 0=(k:ℂ):=by rw [CregB_zero α hα,Kc_matches α hα]
  have Hd:HasDerivAt (CregB α) ((k*ell:ℝ):ℂ) 0:=by
    have H:=CregB_deriv α hα
    rw [Kc_matches α hα] at H
    unfold ell Hilbert18CriticalData.ell
    rw [if_neg hα.ne']
    push_cast
    simpa only [k,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat] using H
  have Hline:HasDerivAt (fun a:ℝ=>(a:ℂ)*I) I 0:=by
    simpa using (HilbertWaveFrequency.ofReal_hasDeriv (0:ℝ)).mul_const I
  have HlineL:HasDerivAt (fun a:ℝ=>((a*L:ℝ):ℂ)*I) ((L:ℂ)*I) 0:=by
    have H:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id (0:ℝ)).mul_const L)
    simpa [Function.comp_def] using H.mul_const I
  have Hd0:HasDerivAt (CregB α) ((k*ell:ℝ):ℂ) ((fun a:ℝ=>(a:ℂ)*I) 0):=by simpa using Hd
  have HF:=Hd0.scomp (0:ℝ) Hline
  have HF':HasDerivAt (fun a:ℝ=>CregB α ((a:ℂ)*I)) (I*((k*ell:ℝ):ℂ)) 0:=by
    -- scalar derivative into complex domain, then complex derivative.
    simpa [smul_eq_mul,mul_comm] using HF
  have HF2:=HF'.mul HlineL.cexp
  have Hder:HasDerivAt f (((k*(L+ell):ℝ):ℂ)*I) 0:=by
    convert HF2 using 1 <;> simp only [mul_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,one_mul,mul_one,H0,Complex.ofReal_mul,Complex.ofReal_add] <;> ring
  have Hf0:(f 0).im=0:=by simp [f,H0]
  have HIm:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 Hder
  have Hlim:Tendsto (fun a:ℝ=>(f a).im/a) (𝓝[>] (0:ℝ)) (𝓝 (k*(L+ell))) :=by
    simpa [Hf0,div_eq_inv_mul,smul_eq_mul,Complex.mul_im] using HIm.tendsto_slope_zero_right
  have H:=Hlim.const_mul 2
  change Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (2*k*(L+ell)))
  rw [mul_assoc]
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hp:0<a:=ha
  have hn:(a:ℂ)≠0:=ofReal_ne_zero.mpr hp.ne'
  unfold f Cbarnes
  let q:ℂ:=CregB α ((a:ℂ)*I)
  let r:ℂ:=Complex.exp (((a*L:ℝ):ℂ)*I)
  have E : 2*(q/((a:ℂ)*I))*r = -(2*I)*(q*r)/(a:ℂ) := by
    field_simp [hn,I_ne_zero]
    <;> ring_nf <;> rw [Complex.I_sq] <;> ring
  change 2*((q*r).im/a) = (2*(q/((a:ℂ)*I))*r).re
  rw [E,Complex.div_ofReal_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero,zero_sub,mul_one,one_mul,neg_neg]
  norm_num
  ring

theorem half_joint_limit (L:ℝ):
    Tendsto (fun a:ℝ=>(2*Cbarnes (1/2) ((a:ℂ)*I)*Complex.exp (((a*L:ℝ):ℂ)*I)).re)
      (𝓝[>] (0:ℝ)) (𝓝 (2*Hilbert18CriticalData.K (1/2))) :=by
  have HC:ContinuousAt (fun a:ℝ=>halfReg ((a:ℂ)*I)) 0:=
    halfReg_deriv.continuousAt.comp_of_eq (by fun_prop) (by norm_num)
  have HE:ContinuousAt (fun a:ℝ=>Complex.exp (((a*L:ℝ):ℂ)*I)) 0:=by fun_prop
  have Hc:ContinuousAt (fun a:ℝ=>(2*halfReg ((a:ℂ)*I)*Complex.exp (((a*L:ℝ):ℂ)*I)).re) 0:=Complex.continuous_re.continuousAt.comp ((continuousAt_const.mul HC).mul HE)
  have H:=Hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have H0:((2:ℂ)*halfReg ((0:ℝ):ℂ)*Complex.exp 0).re=2*Hilbert18CriticalData.K (1/2):=by
    simp [halfReg_zero,Kh_matches,Complex.mul_re]
  have H1:Tendsto (fun a:ℝ=>(2*halfReg ((a:ℂ)*I)*Complex.exp (((a*L:ℝ):ℂ)*I)).re) (𝓝[>] (0:ℝ)) (𝓝 (2*Hilbert18CriticalData.K (1/2))):=by
    simpa [halfReg_zero,Kh_matches,Complex.mul_re] using H
  apply H1.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hp:0<a:=ha
  have hne:(a:ℂ)*I≠0:=mul_ne_zero (ofReal_ne_zero.mpr hp.ne') I_ne_zero
  have hg:Gamma ((a:ℂ)*I)≠0:=by
    apply Gamma_ne_zero
    intro n H
    have HH:=congrArg Complex.im H
    simp [Complex.mul_im] at HH
    linarith
  rw [halfReg_eq _ hne hg]

#print axioms pole_joint_limit
#print axioms half_joint_limit
end Hilbert18BarnesEndpoint
