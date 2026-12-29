import Hilbert18HurwitzComplexReal
import Hilbert18HurwitzComplexIntegrals
import Hilbert18BarnesActualC
import HilbertContinuationFinal
open Complex Set Filter
open scoped Topology
namespace Hilbert18BarnesComplexCoeff
open Hilbert18HurwitzComplexAnalytic Hilbert18HurwitzComplexReal Hilbert18HurwitzComplexIntegrals HilbertContinuationLog
set_option maxHeartbeats 1800000

noncomputable def PLc (x:ℂ):ℂ:=LB (x/2)+LB ((x+1)/2)
noncomputable def N (d:ℂ)(b:ℝ):ℂ:=
  ((b:ℂ)-11/8-d^2/2)*(Real.log 2:ℂ)-(Real.log Real.pi:ℂ)+
  2*(PLc (5/2+d)+PLc (5/2-d))-3/2*(PLc 1+PLc 2)+
  PLc (1/2)+PLc (3/2)-PLc (b+1/2)-PLc (b+3/2)+
  PLc (b+2+d)+PLc (b+2-d)-PLc (2+d)-PLc (2-d)-
  (LB (2+d)+LB (2-d))/2

noncomputable def evenC (d:ℂ)(b:ℝ):ℂ:=Complex.exp (N d b+Complex.log (S d)/2+(Real.log 2:ℂ)/4)
noncomputable def CregB (α:ℝ)(d:ℂ):ℂ:=
  evenC d (α-1/2)*Complex.exp (3*d*(Real.log 2:ℂ))*Gamma (1+d)^2*
    (Gamma (1/2+d))⁻¹^2*(Gamma ((α-1/2:ℝ)+d))⁻¹

theorem PLc_real(x:ℝ)(hx:0<x):PLc (x:ℂ)=(Hilbert18BarnesAlgebra.PL x:ℂ):=by
  unfold PLc Hilbert18BarnesAlgebra.PL
  push_cast
  rw [← Complex.ofReal_ofNat,← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_div,LB_real _ (by positivity),LB_real _ (by positivity)]

theorem PLc_analytic(x:ℂ)(hx:0<x.re):AnalyticAt ℂ PLc x:=by
  have H1:0<(x/2).re:=by rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re];positivity
  have H2:0<((x+1)/2).re:=by rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.add_re,Complex.one_re];positivity
  unfold PLc
  exact ((LB_analytic _ H1).comp (f:=fun z:ℂ=>z/2) (by fun_prop (disch:=norm_num))).add ((LB_analytic _ H2).comp (f:=fun z:ℂ=>(z+1)/2) (by fun_prop (disch:=norm_num)))

theorem N_analytic (d:ℂ)(b:ℝ)(hb:0≤b)(hd:-2<d.re)(hd2:d.re<2):AnalyticAt ℂ (fun z=>N z b) d:=by
  have H1:AnalyticAt ℂ (fun z:ℂ=>PLc (5/2+z)) d:=(PLc_analytic _ (by simp [Complex.add_re,Complex.div_re];norm_num;linarith)).comp (by fun_prop (disch:=norm_num))
  have H2:AnalyticAt ℂ (fun z:ℂ=>PLc (5/2-z)) d:=(PLc_analytic _ (by simp [Complex.sub_re,Complex.div_re];norm_num;linarith)).comp (by fun_prop (disch:=norm_num))
  have H3:AnalyticAt ℂ (fun z:ℂ=>PLc ((b:ℂ)+2+z)) d:=(PLc_analytic _ (by simp [Complex.add_re];linarith)).comp (by fun_prop (disch:=norm_num))
  have H4:AnalyticAt ℂ (fun z:ℂ=>PLc ((b:ℂ)+2-z)) d:=(PLc_analytic _ (by simp [Complex.add_re,Complex.sub_re];linarith)).comp (by fun_prop (disch:=norm_num))
  have H5:AnalyticAt ℂ (fun z:ℂ=>PLc (2+z)) d:=(PLc_analytic _ (by simp [Complex.add_re];linarith)).comp (by fun_prop (disch:=norm_num))
  have H6:AnalyticAt ℂ (fun z:ℂ=>PLc (2-z)) d:=(PLc_analytic _ (by simp [Complex.sub_re];linarith)).comp (by fun_prop (disch:=norm_num))
  have H7:AnalyticAt ℂ (fun z:ℂ=>LB (2+z)) d:=(LB_analytic _ (by simp [Complex.add_re];linarith)).comp (by fun_prop (disch:=norm_num))
  have H8:AnalyticAt ℂ (fun z:ℂ=>LB (2-z)) d:=(LB_analytic _ (by simp [Complex.sub_re];linarith)).comp (by fun_prop (disch:=norm_num))
  unfold N
  have H0:AnalyticAt ℂ (fun z:ℂ=>((b:ℂ)-11/8-z^2/2)*(Real.log 2:ℂ)-(Real.log Real.pi:ℂ)) d:=by fun_prop (disch:=norm_num)
  exact ((((((((((H0.add (analyticAt_const.mul (H1.add H2))).sub analyticAt_const).add analyticAt_const).add analyticAt_const).sub analyticAt_const).sub analyticAt_const).add H3).add H4).sub H5).sub H6).sub ((H7.add H8).div analyticAt_const (by norm_num))

theorem evenC_analytic(d:ℂ)(b:ℝ)(hb:0≤b)(hd:-2<d.re)(hd2:d.re<2)(hs:S d∈slitPlane):AnalyticAt ℂ (fun z=>evenC z b) d:=by
  unfold evenC
  exact (((N_analytic d b hb hd hd2).add (((S_analytic d).clog hs).div analyticAt_const (by norm_num))).add analyticAt_const).cexp'

theorem CregB_analytic(α:ℝ)(hα:1/2≤α)(d:ℂ)(hd:-1<d.re)(hd2:d.re<2)(hs:S d∈slitPlane):AnalyticAt ℂ (CregB α) d:=by
  have HG0:DifferentiableOn ℂ Gamma {z:ℂ|0<z.re}:=by
    intro z hz
    exact (Complex.differentiableAt_Gamma z (fun n H=>by
      have HH:=congrArg Complex.re H
      simp at HH
      change 0<z.re at hz
      linarith [show 0≤(n:ℝ) by positivity])).differentiableWithinAt
  have HG1:AnalyticAt ℂ Gamma (1+d):=HG0.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp [Complex.add_re];linarith))
  have HG:AnalyticAt ℂ (fun z:ℂ=>Gamma (1+z)) d:=HG1.comp (f:=fun z:ℂ=>1+z) (by fun_prop (disch:=norm_num))
  have Hinv1:AnalyticAt ℂ (fun z:ℂ=>(Gamma (1/2+z))⁻¹) d:=(Complex.differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop (disch:=norm_num))
  have Hinv2:AnalyticAt ℂ (fun z:ℂ=>(Gamma ((α-1/2:ℝ)+z))⁻¹) d:=(Complex.differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop (disch:=norm_num))
  unfold CregB
  have HE:=evenC_analytic d (α-1/2) (by linarith) (by linarith) hd2 hs
  have Hexp:AnalyticAt ℂ (fun z:ℂ=>Complex.exp (3*z*(Real.log 2:ℂ))) d:=by fun_prop (disch:=norm_num)
  exact (((HE.mul Hexp).mul (HG.pow 2)).mul (Hinv1.pow 2)).mul Hinv2

#print axioms PLc_real
#print axioms PLc_analytic
#print axioms N_analytic
#print axioms evenC_analytic
#print axioms CregB_analytic
end Hilbert18BarnesComplexCoeff
