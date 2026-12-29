import Hilbert18BarnesLaurent
import Hilbert18ExplicitPhase
open Complex Set Filter
open scoped Topology ComplexConjugate
namespace Hilbert18BarnesCriticalMatch
open Hilbert18BarnesLaurent Hilbert18BarnesComplexCoeff Hilbert18BarnesImaginary Hilbert18BarnesConjugation HilbertContinuationLog Hilbert18AmplitudeContinuous
set_option maxHeartbeats 1600000

theorem even_zero_real (b:ℝ):∃ x:ℝ,0<x ∧ evenC 0 b=(x:ℂ):=by
  have H:=N_conj 0 b
  simp only [map_zero] at H
  have HI:(N 0 b).im=0:=by have HH:=congrArg Complex.im H;simp at HH;linarith
  have E:N 0 b=((N 0 b).re:ℂ):=by apply Complex.ext <;> simp [HI]
  have Hpi:0<Real.pi/2:=by positivity
  refine ⟨Real.exp ((N 0 b).re+Real.log (Real.pi/2)/2+Real.log 2/4),Real.exp_pos _,?_⟩
  unfold evenC
  rw [E,S_zero,← Complex.ofReal_log Hpi.le,Complex.ofReal_exp]
  congr 1
  push_cast
  rfl

theorem Kc_real (α:ℝ)(hα:1/2<α):∃ x:ℝ,0<x ∧ Kc α=(x:ℂ):=by
  obtain ⟨x,hx,HE⟩:=even_zero_real (α-1/2)
  refine ⟨x/(Real.pi*Real.Gamma (α-1/2)),div_pos hx (mul_pos Real.pi_pos (Real.Gamma_pos_of_pos (by linarith))),?_⟩
  unfold Kc
  rw [HE,Gamma_ofReal]
  push_cast
  rfl

theorem Kh_real:∃ x:ℝ,0<x ∧ Kh=(x:ℂ):=by
  obtain ⟨x,hx,HE⟩:=even_zero_real 0
  exact ⟨x/Real.pi,div_pos hx Real.pi_pos,by unfold Kh;rw [HE,Complex.ofReal_div]⟩

theorem regular_amp_limit (α:ℝ)(hα:1/2≤α):
    Tendsto (fun a:ℝ=>regularAmplitude α a/2) (𝓝[>] (0:ℝ)) (𝓝 (Hilbert18CriticalData.K α)):=by
  have H:ContinuousWithinAt (regularAmplitude α) (Icc 0 1) 0:=regularAmplitude_cont α 1 hα (by norm_num) 0 (by norm_num)
  have Hmem:Icc (0:ℝ) 1∈𝓝[>] 0:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:(0:ℝ)<1))] with a ha h1
    exact ⟨ha.le,h1.le⟩
  exact (H.mono_of_mem_nhdsWithin Hmem).div_const 2

theorem Kc_matches(α:ℝ)(hα:1/2<α):Kc α=(Hilbert18CriticalData.K α:ℂ):=by
  let g:=fun a:ℝ=>‖CregB α ((a:ℂ)*I)‖
  have Hcont:ContinuousAt (CregB α) 0:=(CregB_deriv α hα).continuousAt
  have HI:ContinuousAt (fun a:ℝ=>(a:ℂ)*I) 0:=by fun_prop
  have Hlim:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 ‖Kc α‖):=by
    have H:=(((show ContinuousAt (fun a:ℝ=>CregB α ((a:ℂ)*I)) 0 from Hcont.comp_of_eq HI (by simp))).norm.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
    simpa only [g,Complex.ofReal_zero,zero_mul,CregB_zero α hα] using H
  have H2:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (Hilbert18CriticalData.K α)):=by
    apply (regular_amp_limit α hα.le).congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hp:0<a:=ha
    have hne:(a:ℂ)*I≠0:=mul_ne_zero (ofReal_ne_zero.mpr hp.ne') I_ne_zero
    have E:CregB α ((a:ℂ)*I)=((a:ℂ)*I)*Cbarnes α ((a:ℂ)*I):=by unfold Cbarnes;field_simp [hne,ofReal_ne_zero.mpr hp.ne',I_ne_zero]
    unfold g
    rw [E,exact_above a α hp hα.le,norm_mul,norm_mul,norm_I,mul_one,norm_div,norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,← HilbertAmplitudeEquality.amplitude_eq a α hp,regularAmplitude_eq α a hα.le hp,if_neg hα.ne']
    ring
  obtain ⟨x,hx,HE⟩:=Kc_real α hα
  have H:=tendsto_nhds_unique Hlim H2
  rw [HE,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at H
  rw [HE,H]

theorem Kh_matches:Kh=(Hilbert18CriticalData.K (1/2):ℂ):=by
  let g:=fun a:ℝ=>‖halfReg ((a:ℂ)*I)‖
  have Hcont:=halfReg_deriv.continuousAt
  have HI:ContinuousAt (fun a:ℝ=>(a:ℂ)*I) 0:=by fun_prop
  have Hlim:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 ‖Kh‖):=by
    have H:=(((show ContinuousAt (fun a:ℝ=>halfReg ((a:ℂ)*I)) 0 from Hcont.comp_of_eq HI (by simp))).norm.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
    simpa only [g,Complex.ofReal_zero,zero_mul,halfReg_zero] using H
  have H2:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (Hilbert18CriticalData.K (1/2))) :=by
    apply (regular_amp_limit (1/2) le_rfl).congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hp:0<a:=ha
    have hne:(a:ℂ)*I≠0:=mul_ne_zero (ofReal_ne_zero.mpr hp.ne') I_ne_zero
    have hg:Gamma ((a:ℂ)*I)≠0:=by
      apply Gamma_ne_zero
      intro n H
      have HH:=congrArg Complex.im H
      simp [Complex.mul_im] at HH
      linarith
    unfold g
    rw [← halfReg_eq _ hne hg,exact_above a (1/2) hp le_rfl,norm_div,norm_ofNat,← HilbertAmplitudeEquality.amplitude_eq a (1/2) hp,regularAmplitude_eq (1/2) a le_rfl hp,if_pos rfl,one_mul]
  obtain ⟨x,hx,HE⟩:=Kh_real
  have H:=tendsto_nhds_unique Hlim H2
  rw [HE,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at H
  rw [HE,H]

theorem Barnes_phase(α a:ℝ)(hα:1/2≤α)(ha:0<a):
    Hilbert18PhaseGammaRatio.unit (Cbarnes α ((a:ℂ)*I))=Hilbert18ExplicitPhase.ei (Hilbert18Statement.theta α a):=by
  rw [exact_above a α ha hα,Hilbert18PhaseGammaRatio.unit_div,Hilbert18ExplicitPhase.complexAmplitude_phase α a hα ha]
  have H:Hilbert18PhaseGammaRatio.unit (2:ℂ)=1:=by norm_num [Hilbert18PhaseGammaRatio.unit]
  rw [H,div_one]

#print axioms even_zero_real
#print axioms Kc_real
#print axioms Kh_real
#print axioms regular_amp_limit
#print axioms Kc_matches
#print axioms Kh_matches
#print axioms Barnes_phase
end Hilbert18BarnesCriticalMatch
