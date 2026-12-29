import HilbertExplicitEvaluation
import HilbertPositiveRate
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
open Filter Set Complex MeasureTheory
open scoped Topology ComplexConjugate
namespace HilbertRawAmplitude
open HilbertExplicitEvaluation HilbertLeadingSum HilbertWaveDensity HilbertWaveFrequency
  HilbertStatement PositiveHilbertFactor
set_option maxHeartbeats 1000000

noncomputable def L (a α:ℝ) : ℝ:=Real.exp (Lstar a (Real.cosh (Real.pi*a))+J a (α-1/2))
noncomputable def rawAmplitude (a α:ℝ):ℂ :=
  ((2*(a^2+1/4)*L a α/hY a (a^2):ℝ):ℂ)*B α a*continuousAmplitude a

theorem rotate_arg (a α N:ℝ) :
    (‖B α a‖:ℂ)*Complex.exp ((angle a α N:ℂ)*I)=B α a*phase (Real.log N) a := by
  calc
    _ = ((‖B α a‖:ℂ)*Complex.exp ((Complex.arg (B α a):ℂ)*I))*phase (Real.log N) a := by
      unfold angle phase
      rw [mul_assoc,← Complex.exp_add]
      congr 2
      push_cast
      ring
    _ = _ := by rw [Complex.norm_mul_exp_arg_mul_I]

theorem raw_phase (a α N:ℝ) :
    (a^2+1/4)*L a α*(2*‖B α a‖*(Complex.exp ((angle a α N:ℂ)*I)*continuousAmplitude a).re)/hY a (a^2)
      =(rawAmplitude a α*phase (Real.log N) a).re := by
  have H := rotate_arg a α N
  unfold rawAmplitude
  have H1 : ((2*(a^2+1/4)*L a α/hY a (a^2):ℝ):ℂ)*B α a*continuousAmplitude a*phase (Real.log N) a=
      ((2*(a^2+1/4)*L a α/hY a (a^2):ℝ):ℂ)*(B α a*phase (Real.log N) a)*continuousAmplitude a:=by ring
  rw [H1,← H]
  simp only [mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

#print axioms rotate_arg
#print axioms raw_phase
end HilbertRawAmplitude
