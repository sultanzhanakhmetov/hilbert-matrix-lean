import Hilbert18BarnesComplexRealEq
import Hilbert18ContinuationAnalyticStrip
open Complex Set Filter
open scoped Topology
namespace Hilbert18BarnesBridge
open HilbertContinuationCoefficient HilbertContinuationKernel HilbertContinuationLog Hilbert18BarnesStrip Hilbert18BarnesComplexCoeff Hilbert18BarnesComplexRealEq
set_option maxHeartbeats 2000000

noncomputable def Ewide (b:ℝ)(d:ℂ):ℂ:=Complex.exp (V0 d*(Real.log 4+Real.eulerMascheroniConstant:ℝ)+Complex.log (S d)/2-(Real.log 2:ℂ)/4+HilbertContinuationAnalytic.I b d)
noncomputable def Cwide (α:ℝ)(d:ℂ):ℂ:=
  (1/2+d)*Ewide (α-1/2) d*Gamma (α:ℂ)*Gamma (1+2*d)*
     (Gamma (1/2+d))⁻¹^2*(Gamma ((α-1/2:ℝ)+d))⁻¹/2

theorem Ewide_eq (b:ℝ)(d:ℂ)(x:ℝ)(hx:0<x)(h:S d=(x:ℂ)):Ewide b d=E b d:=by
  unfold Ewide E H0
  rw [h,← Complex.ofReal_log hx.le,show ((x:ℂ)^2/2)=((x^2/2:ℝ):ℂ) by push_cast;ring,
    ← Complex.ofReal_log (by positivity),Real.log_div (pow_ne_zero _ hx.ne') (by norm_num),Real.log_pow]
  push_cast
  congr 1
  ring

theorem Cwide_eq (α:ℝ)(d:ℂ)(x:ℝ)(hx:0<x)(h:S d=(x:ℂ)):Cwide α d=Creg α d:=by
  unfold Cwide Creg
  rw [Ewide_eq _ _ x hx h]

theorem Cwide_real (d α:ℝ)(hd:0<d)(hd1:d<1)(hα:1/2≤α):Cwide α (d:ℂ)=CregB α (d:ℂ):=by
  have HS:0<Real.sin (Real.pi/2*d)/d:=div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])) hd
  rw [Cwide_eq α _ _ HS (S_real d hd),CregB_real d α hd hd1 hα]
  have H:=HilbertContinuationBelow.Cext_below d α hd hd1 hα
  rw [← HilbertBelowTheorem6.C_eq_article d α hd hd1 hα] at H
  unfold Cext at H
  -- use multiplication to clear d.
  have H' := (div_eq_iff (ofReal_ne_zero.mpr hd.ne')).mp H
  rw [H']
  push_cast
  ring

theorem Ewide_analytic (b:ℝ)(hb:0≤b)(d:ℂ)(hd:|d.re|<1):AnalyticAt ℂ (Ewide b) d:=by
  have HD:DifferentiableOn ℂ (HilbertContinuationAnalytic.I b) {z:ℂ| |z.re|<1}:=by
    intro z hz
    exact (Hilbert18ContinuationAnalyticStrip.I_diff b hb z hz).differentiableWithinAt
  have hOp:IsOpen {z:ℂ| |z.re|<1}:=isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have HI:=HD.analyticAt (hOp.mem_nhds hd)
  have HV:AnalyticAt ℂ V0 d:=analyticAt_const.sub (analyticAt_id.pow 2 |>.div analyticAt_const (by norm_num))
  have hh:=abs_lt.mp hd
  have HL:AnalyticAt ℂ (fun z=>Complex.log (S z)) d:=(S_analytic d).clog (S_slit d (by linarith [hh.1]) (by linarith [hh.2]))
  unfold Ewide
  exact ((((HV.mul analyticAt_const).add (HL.div analyticAt_const (by norm_num))).sub analyticAt_const).add HI).cexp'

theorem Cwide_analytic (α:ℝ)(hα:1/2≤α)(d:ℂ)(hd:-1/4<d.re)(hd1:d.re<1):AnalyticAt ℂ (Cwide α) d:=by
  have HE:=Ewide_analytic (α-1/2) (by linarith) d (abs_lt.mpr ⟨by linarith,hd1⟩)
  have hpos:0<(1+2*d).re:=by simp [Complex.mul_re];linarith
  have HG0:DifferentiableOn ℂ Gamma {z:ℂ|0<z.re}:=by
    intro z hz
    exact (Complex.differentiableAt_Gamma z (fun n H=>by
      have HH:=congrArg Complex.re H
      simp at HH
      change 0<z.re at hz
      linarith [show 0≤(n:ℝ) by positivity])).differentiableWithinAt
  have HG1:AnalyticAt ℂ Gamma (1+2*d):=HG0.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos)
  have HG:AnalyticAt ℂ (fun z:ℂ=>Gamma (1+2*z)) d:=HG1.comp (f:=fun z:ℂ=>1+2*z) (by fun_prop)
  have Hinv1:AnalyticAt ℂ (fun z:ℂ=>(Gamma (1/2+z))⁻¹) d:=(Complex.differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop)
  have Hinv2:AnalyticAt ℂ (fun z:ℂ=>(Gamma ((α-1/2:ℝ)+z))⁻¹) d:=(Complex.differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop)
  unfold Cwide
  have HA:AnalyticAt ℂ (fun z:ℂ=>1/2+z) d:=analyticAt_const.add analyticAt_id
  exact (((((HA.mul HE).mul analyticAt_const).mul HG).mul (Hinv1.pow 2)).mul Hinv2).div analyticAt_const (by norm_num)

theorem Cwide_identity(α:ℝ)(hα:1/2≤α)(d:ℂ)(hd:-1/4<d.re)(hd1:d.re<1):Cwide α d=CregB α d:=by
  let U:Set ℂ:={z | -1/4<z.re ∧ z.re<1}
  have hU:Convex ℝ U:=(convex_halfSpace_re_gt (-1/4)).inter (convex_halfSpace_re_lt 1)
  have hL:AnalyticOnNhd ℂ (Cwide α) U:=fun z hz=>Cwide_analytic α hα z hz.1 hz.2
  have hR:AnalyticOnNhd ℂ (CregB α) U:=fun z hz=>CregB_analytic α hα z (by linarith [hz.1]) (by linarith [hz.2]) (S_slit z (by linarith [hz.1]) (by linarith [hz.2]))
  have h0:(0:ℂ)∈U:=by norm_num [U]
  have hE:∃ᶠ z in 𝓝[≠] (0:ℂ),Cwide α z=CregB α z:=by
    rw [frequently_iff_seq_forall]
    let y:=fun n:ℕ=>(1:ℝ)/(n+2)
    have hy(n:ℕ):0<y n:=by dsimp [y];positivity
    have hy1(n:ℕ):y n<1:=by dsimp [y];apply (div_lt_iff₀ (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) n]
    refine ⟨fun n=>(y n:ℂ),?_,fun n=>Cwide_real (y n) α (hy n) (hy1 n) hα⟩
    rw [tendsto_nhdsWithin_iff]
    constructor
    · rw [← Complex.ofReal_zero,tendsto_ofReal_iff]
      simpa [y,one_div] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
    · exact Eventually.of_forall fun n=>by simpa using (ofReal_ne_zero.mpr (hy n).ne')
  exact hL.eqOn_of_preconnected_of_frequently_eq hR hU.isPreconnected h0 hE ⟨hd,hd1⟩

#print axioms Ewide_eq
#print axioms Cwide_eq
#print axioms Cwide_real
#print axioms Ewide_analytic
#print axioms Cwide_analytic
#print axioms Cwide_identity
end Hilbert18BarnesBridge
