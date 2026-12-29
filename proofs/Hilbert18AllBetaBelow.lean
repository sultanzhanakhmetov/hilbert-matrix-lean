import Hilbert18BelowComplexCoefficient
import Hilbert18BarnesBelow
open Complex Set Filter
open scoped Topology
namespace Hilbert18AllBetaBelow
open Hilbert18BarnesImaginary Hilbert18BelowComplexCoefficient HilbertStatement HilbertTailFinal
set_option maxHeartbeats 1000000

theorem lambda_minus(u:ℝ):(-3/8+(1+(u:ℂ)*I)-(1+(u:ℂ)*I)^2/2:ℂ)=(Hilbert18MinusKernel.w0 u:ℂ):=by
  unfold Hilbert18MinusKernel.w0
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem minus_centered (u α:ℝ)(hu:0≤u)(hα:1/2≤α):
    Tendsto (fun n:ℕ=>(detHilbert n α (Hilbert18MinusKernel.beta u):ℂ)/
      ((anchor α n)^(Hilbert18MinusKernel.w0 u):ℝ)/Cbarnes α (1+(u:ℂ)*I)) atTop (𝓝 1):=by
  rw [exact_minus u α hu hα]
  have H:=Hilbert18MinusCentered.below_main_centered u α hu trivial hα
  have HC:=Complex.continuous_ofReal.continuousAt.tendsto.comp H
  simp only [Complex.ofReal_one,Function.comp_def] at HC
  apply HC.congr
  intro n
  push_cast
  ring

theorem C_minus_positive(u α:ℝ)(hu:0≤u)(hα:1/2≤α):0<(Cbarnes α (1+(u:ℂ)*I)).re ∧ (Cbarnes α (1+(u:ℂ)*I)).im=0:=by
  rw [exact_minus u α hu hα]
  exact ⟨Real.exp_pos _,rfl⟩

#print axioms lambda_minus
#print axioms minus_centered
#print axioms C_minus_positive
end Hilbert18AllBetaBelow
