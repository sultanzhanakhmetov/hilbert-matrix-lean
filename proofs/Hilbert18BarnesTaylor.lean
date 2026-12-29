import Hilbert18BarnesLaurent
open Complex Filter Set Asymptotics
open scoped Topology
namespace Hilbert18BarnesTaylor
open Hilbert18BarnesLaurent Hilbert18BarnesComplexCoeff Hilbert18BarnesImaginary Hilbert18BarnesStrip
set_option maxHeartbeats 1600000

theorem analytic_taylor (f:ℂ→ℂ)(h:AnalyticAt ℂ f 0):
    (fun z=>f z-(f 0+deriv f 0*z)) =O[𝓝 (0:ℂ)] (fun z=>‖z‖^2):=by
  obtain ⟨p,hp⟩:=h
  have H:=hp.isBigO_sub_partialSum_pow 2
  have HE(z:ℂ):p.partialSum 2 z=f 0+deriv f 0*z:=by
    unfold FormalMultilinearSeries.partialSum
    rw [Finset.sum_range_succ,Finset.sum_range_one,hp.coeff_zero,hp.deriv]
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    simp only [pow_one,FormalMultilinearSeries.coeff,smul_eq_mul]
    have E:(1:Fin 1→ℂ)=(fun _=>1):=rfl
    rw [E]
    ring
  simpa only [zero_add,HE] using H

theorem CregB_taylor(α:ℝ)(hα:1/2<α):
    (fun d=>CregB α d-Kc α*(1+((7*Real.log 2-HilbertCriticalRegularAmplitude.ψ (α-1/2):ℝ):ℂ)*d))=O[𝓝 (0:ℂ)](fun d=>‖d‖^2):=by
  have H:=analytic_taylor (CregB α) (CregB_analytic α hα.le 0 (by norm_num) (by norm_num) (S_slit 0 (by norm_num) (by norm_num)))
  rw [CregB_zero α hα,(CregB_deriv α hα).deriv] at H
  refine H.congr' ?_ (EventuallyEq.rfl)
  exact Eventually.of_forall fun d=>by ring

theorem halfReg_analytic:AnalyticAt ℂ halfReg 0:=by
  have HE:=evenC_analytic 0 0 (by norm_num) (by norm_num) (by norm_num) (S_slit 0 (by norm_num) (by norm_num))
  have HG(q:ℝ)(hq:0<q):AnalyticAt ℂ Gamma (q:ℂ):=by
    have HD:DifferentiableOn ℂ Gamma {w:ℂ | 0<w.re}:=by
      intro w hw
      exact (Complex.differentiableAt_Gamma w (fun n H=>by have HH:=congrArg Complex.re H;simp at HH;change 0<w.re at hw;linarith [Nat.cast_nonneg (α:=ℝ) n])).differentiableWithinAt
    exact HD.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hq))
  have H1a:AnalyticAt ℂ Gamma ((fun d:ℂ=>1+d) 0):=by simpa using HG 1 (by norm_num)
  have H1:AnalyticAt ℂ (fun d:ℂ=>Gamma (1+d)) 0:=H1a.comp (f:=fun d:ℂ=>1+d) (by fun_prop)
  have H2:AnalyticAt ℂ (fun d:ℂ=>(Gamma (1/2+d))⁻¹) 0:=(Complex.differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop)
  have HX:AnalyticAt ℂ (fun d:ℂ=>Complex.exp (3*d*(Real.log 2:ℂ))) 0:=by fun_prop
  exact ((HE.mul HX).mul H1).mul (H2.pow 2)

theorem halfReg_taylor:
    (fun d=>halfReg d-Kh*(1+((7*Real.log 2+Real.eulerMascheroniConstant:ℝ):ℂ)*d))=O[𝓝 (0:ℂ)](fun d=>‖d‖^2):=by
  have H:=analytic_taylor halfReg halfReg_analytic
  rw [halfReg_zero,halfReg_deriv.deriv] at H
  refine H.congr' ?_ (EventuallyEq.rfl)
  exact Eventually.of_forall fun d=>by ring

theorem halfReg_eventual:Cbarnes (1/2)=ᶠ[𝓝[≠] (0:ℂ)]halfReg:=by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) (by norm_num:0<(1:ℝ)))] with d hd hball
  have hn:d≠0:=hd
  have hh:‖d‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hball
  have hg:Gamma d≠0:=by
    apply Gamma_ne_zero
    intro n H
    cases n with
    | zero => exact hn (by simpa using H)
    | succ n =>
      have Hn:1≤‖d‖:=by rw [H,norm_neg,norm_natCast];exact_mod_cast Nat.succ_pos n
      linarith
  exact halfReg_eq d hn hg

theorem half_taylor_punctured:
    (fun d=>Cbarnes (1/2) d-Kh*(1+((7*Real.log 2+Real.eulerMascheroniConstant:ℝ):ℂ)*d))=O[𝓝[≠] (0:ℂ)](fun d=>‖d‖^2):=
  (halfReg_taylor.mono nhdsWithin_le_nhds).congr' (halfReg_eventual.symm.sub EventuallyEq.rfl) EventuallyEq.rfl

theorem pole_taylor_punctured(α:ℝ)(hα:1/2<α):
    (fun d=>d*Cbarnes α d-Kc α*(1+((7*Real.log 2-HilbertCriticalRegularAmplitude.ψ (α-1/2):ℝ):ℂ)*d))=O[𝓝[≠] (0:ℂ)](fun d=>‖d‖^2):=by
  refine (CregB_taylor α hα).mono nhdsWithin_le_nhds |>.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hn:d≠0:=hd
  unfold Cbarnes
  field_simp [hn]
  <;> ring

#print axioms analytic_taylor
#print axioms CregB_taylor
#print axioms halfReg_analytic
#print axioms halfReg_taylor
#print axioms halfReg_eventual
#print axioms half_taylor_punctured
#print axioms pole_taylor_punctured
end Hilbert18BarnesTaylor
