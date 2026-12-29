import Hilbert18BarnesCriticalMatch
import Hilbert18BarnesTaylor
import Hilbert18AllBetaBelow
import Hilbert18CosineUniform
import Mathlib.Analysis.Meromorphic.Order
open Complex Filter Set Asymptotics
open scoped Topology
namespace Hilbert18ArticleBarnes
open Hilbert18BarnesImaginary Hilbert18BarnesComplexCoeff Hilbert18BarnesStrip Hilbert18BarnesCriticalMatch Hilbert18BarnesTaylor Hilbert18BarnesLaurent
set_option maxHeartbeats 1600000

noncomputable def Cdirect(α:ℝ)(d:ℂ):ℂ:=evenC d (α-1/2)*Complex.exp (3*d*(Real.log 2:ℂ))*Gamma (1+d)*Gamma d*(Gamma (1/2+d))⁻¹^2*(Gamma ((α-1/2:ℝ)+d))⁻¹

theorem Cdirect_eq(α:ℝ)(d:ℂ)(hd:d≠0):Cdirect α d=Cbarnes α d:=by
  unfold Cdirect Cbarnes CregB
  rw [add_comm 1 d,Gamma_add_one d hd]
  field_simp [hd]
  <;> ring

theorem Cdirect_meromorphic(α:ℝ)(hα:1/2≤α):
    MeromorphicOn (Cdirect α) {d:ℂ | -2<d.re ∧ d.re<2}:=by
  intro d hd
  have HE:= (evenC_analytic d (α-1/2) (by linarith) hd.1 hd.2 (S_slit d hd.1 hd.2)).meromorphicAt
  have HX:AnalyticAt ℂ (fun z:ℂ=>Complex.exp (3*z*(Real.log 2:ℂ))) d:=by fun_prop
  have HG1:MeromorphicAt (fun z:ℂ=>Gamma (1+z)) d:=(MeromorphicOn.Gamma (1+d) (mem_univ _)).comp_analyticAt (f:=Gamma) (g:=fun z:ℂ=>1+z) (by fun_prop)
  have HGd:=MeromorphicOn.Gamma d (mem_univ _)
  have Hinv1:AnalyticAt ℂ (fun z:ℂ=>(Gamma (1/2+z))⁻¹) d:=(Complex.differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop)
  have Hinv2:AnalyticAt ℂ (fun z:ℂ=>(Gamma ((α-1/2:ℝ)+z))⁻¹) d:=(Complex.differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop)
  unfold Cdirect
  exact ((((HE.mul HX.meromorphicAt).mul HG1).mul HGd).mul (Hinv1.pow 2).meromorphicAt).mul Hinv2.meromorphicAt

theorem even_nonzero (d:ℂ)(b:ℝ):evenC d b≠0:=Complex.exp_ne_zero _

theorem pole_expansion (α:ℝ)(hα:1/2<α):
    (fun d=>d*Cbarnes α d-(Hilbert18CriticalData.K α:ℂ)*(1+(Hilbert18CriticalData.ell α:ℂ)*d))
      =O[𝓝[≠] (0:ℂ)] (fun d=>‖d‖^2):=by
  have H:=pole_taylor_punctured α hα
  rw [Kc_matches α hα] at H
  rw [Hilbert18CriticalData.ell,if_neg hα.ne']
  exact H

theorem half_expansion:
    (fun d=>Cbarnes (1/2) d-(Hilbert18CriticalData.K (1/2):ℂ)*(1+(Hilbert18CriticalData.ell (1/2):ℂ)*d))
      =O[𝓝[≠] (0:ℂ)] (fun d=>‖d‖^2):=by
  have H:=half_taylor_punctured
  rw [Kh_matches] at H
  simpa [Hilbert18CriticalData.ell] using H

theorem K_positive(α:ℝ)(hα:1/2≤α):0<Hilbert18CriticalData.K α:=by
  unfold Hilbert18CriticalData.K
  exact div_pos (Hilbert18AmplitudeContinuous.regularAmplitude_pos α 0 hα) (by norm_num)

open HilbertStatement Hilbert18UniformWave Hilbert18UniformDeterminant Hilbert18UniformPositiveRate Hilbert18DeterminantUniform
open HilbertRawAmplitude HilbertTailFinal HilbertPivotLogBounds PositiveHilbertFactor HilbertWaveFrequency

theorem leading_barnes (α a N:ℝ)(ha:0<a):
    Real.exp (logConstant a α)*((a^2+1/4)/hY a (a^2)*leading α a (Real.log N))=
      (rawAmplitude a α*phase (Real.log N) a).re:=by
  have HL:Real.exp (logConstant a α)=L a α:=by unfold logConstant L;rw [if_neg ha.ne']
  rw [HL,leading,if_neg ha.ne',← raw_phase a α N]
  unfold HilbertLeadingSum.angle
  ring

theorem uniform_barnes_positive (α A:ℝ)(hα:1/2≤α)(hA:0<A):
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Ioc 0 A,
      let N:=anchor α n
      |N^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))-
       (2*Cbarnes α ((a:ℂ)*I)*Complex.exp (((a*Real.log N:ℝ):ℂ)*I)).re|
      ≤C*waveScale α a (Real.log N)/N^2:=by
  obtain ⟨C,hC,H⟩:=actual_det_uniform α A hα hA
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with n hn a ha
  have Hn:=hn a ⟨ha.1.le,ha.2⟩
  dsimp only at Hn ⊢
  rw [leading_barnes α a (anchor α n) ha.1, HilbertAmplitudeEquality.amplitude_eq a α ha.1,phase_eq] at Hn
  have E:2*Cbarnes α ((a:ℂ)*I)=complexAmplitude α a (Real.cosh (Real.pi*a)):=by rw [exact_above a α ha.1 hα];ring
  rw [E]
  exact Hn

#print axioms Cdirect_eq
#print axioms Cdirect_meromorphic
#print axioms even_nonzero
#print axioms pole_expansion
#print axioms half_expansion
#print axioms K_positive
#print axioms uniform_barnes_positive
end Hilbert18ArticleBarnes
