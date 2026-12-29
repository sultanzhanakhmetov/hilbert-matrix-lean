import HilbertContinuationAnalytic
import HilbertContinuationLog
import Mathlib.Analysis.Meromorphic.Complex
open Complex Set Filter
open scoped Topology
namespace HilbertContinuationCoefficient
open HilbertContinuationKernel HilbertContinuationAnalytic HilbertContinuationLog
set_option maxHeartbeats 1800000

noncomputable def Dom : Set ℂ:={w:ℂ | w∈U ∧ -1/4<w.re}
noncomputable def E (b:ℝ) (w:ℂ):ℂ:=
  Complex.exp (V0 w*(Real.log 4+Real.eulerMascheroniConstant:ℝ)+Complex.log (H0 w)/4+I b w)

noncomputable def Creg (α:ℝ) (w:ℂ):ℂ:=
  (1/2+w)*E (α-1/2) w*Gamma (α:ℂ)*Gamma (1+2*w)*
     (Gamma (1/2+w))⁻¹^2*(Gamma ((α-1/2:ℝ)+w))⁻¹/2
noncomputable def Cext (α:ℝ) (w:ℂ):ℂ:=Creg α w/w

theorem Dom_open : IsOpen Dom:=by
  unfold Dom
  exact U_open.inter (isOpen_lt continuous_const Complex.continuous_re)

theorem segment_in_Dom (d:ℝ) (hd:0≤d) (hd1:d<1):(d:ℂ)∈Dom:=by
  exact ⟨segment_in_U d hd hd1,by change -1/4<d;linarith⟩

theorem E_analytic (b:ℝ) (hb:0≤b) (w:ℂ) (hw:w∈U):AnalyticAt ℂ (E b) w:=by
  have Hd:DifferentiableOn ℂ (I b) (Metric.ball 0 1):=by
    intro z hz
    have h:‖z‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hz
    exact (I_diff b hb z h).differentiableWithinAt
  have HI:AnalyticAt ℂ (I b) w:=Hd.analyticAt (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball,dist_zero_right] using hw.1))
  unfold E
  have HV:AnalyticAt ℂ V0 w:=analyticAt_const.sub (analyticAt_id.pow 2 |>.div analyticAt_const (by norm_num))
  have HL:=log_analytic w hw
  exact (((HV.mul analyticAt_const).add (HL.div analyticAt_const (by norm_num))).add HI).cexp'

theorem Creg_analytic (α:ℝ) (hα:1/2≤α) (w:ℂ) (hw:w∈Dom):AnalyticAt ℂ (Creg α) w:=by
  have HE:=E_analytic (α-1/2) (by linarith) w hw.1
  have hpos:0<(1+2*w).re:=by
    have H: -1/4<w.re:=hw.2
    simp [Complex.mul_re]
    linarith
  have HG0:DifferentiableOn ℂ Gamma {z:ℂ|0<z.re}:=by
    intro z hz
    exact (Complex.differentiableAt_Gamma z (fun n H=>by
      have HH:=congrArg Complex.re H
      simp at HH
      change 0<z.re at hz
      linarith [show 0≤(n:ℝ) by positivity])).differentiableWithinAt
  have HG1:AnalyticAt ℂ Gamma (1+2*w):=HG0.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos)
  have Hlin:AnalyticAt ℂ (fun z:ℂ=>1+2*z) w:=analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have HG:AnalyticAt ℂ (fun z:ℂ=>Gamma (1+2*z)) w:=HG1.comp (f := fun z:ℂ=>1+2*z) Hlin
  have Hinv1:AnalyticAt ℂ (fun z:ℂ=>(Gamma (1/2+z))⁻¹) w:=
    (Complex.differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop)
  have Hinv2:AnalyticAt ℂ (fun z:ℂ=>(Gamma ((α-1/2:ℝ)+z))⁻¹) w:=
    (Complex.differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop)
  unfold Creg
  have HA:AnalyticAt ℂ (fun z:ℂ=>1/2+z) w:=analyticAt_const.add analyticAt_id
  exact (((((HA.mul HE).mul analyticAt_const).mul HG).mul (Hinv1.pow 2)).mul Hinv2).div analyticAt_const (by norm_num)

theorem Cext_meromorphic (α:ℝ) (hα:1/2≤α):MeromorphicOn (Cext α) Dom:=by
  have H:AnalyticOnNhd ℂ (Creg α) Dom:=fun w hw=>Creg_analytic α hα w hw
  have Hid:AnalyticOnNhd ℂ (fun w:ℂ=>w) Dom:=fun _ _=>analyticAt_id
  exact H.meromorphicOn.fun_div Hid.meromorphicOn

theorem Creg_zero_b_pos (α:ℝ) (hα:1/2<α):Creg α 0≠0:=by
  unfold Creg E
  have Hα:Gamma (α:ℂ)≠0:=Gamma_ne_zero_of_re_pos (by change 0<α;linarith)
  have Hb:Gamma (((α-1/2:ℝ):ℂ)+0)≠0:=Gamma_ne_zero_of_re_pos (by simp;linarith)
  have Hhalf:Gamma (1/2:ℂ)≠0:=Gamma_ne_zero_of_re_pos (by norm_num)
  simp only [add_zero,mul_zero,Gamma_one,mul_one] at *
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) Hα) (pow_ne_zero 2 (inv_ne_zero Hhalf))) (inv_ne_zero Hb)) (by norm_num)

#print axioms Dom_open
#print axioms segment_in_Dom
#print axioms E_analytic
#print axioms Creg_analytic
#print axioms Cext_meromorphic
#print axioms Creg_zero_b_pos
end HilbertContinuationCoefficient
