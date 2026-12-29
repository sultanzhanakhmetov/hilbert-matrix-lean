import Hilbert18UniformDeterminant
import Hilbert18ConstantContinuous
open Filter Set
open scoped Topology
namespace Hilbert18DeterminantUniform
open Hilbert18UniformWave Hilbert18UniformDeterminant Hilbert18UniformPositiveRate Hilbert18ConstantContinuous HilbertStatement HilbertTailFinal PositiveHilbertFactor

/-- Uniform determinant estimate with the coefficient written as its real
integral evaluation, prior to identification with the Barnes expression. -/
theorem actual_det_uniform (α A:ℝ) (hα:1/2≤α) (hA:0<A) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 A,
    let N:=anchor α n
    |N^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a)) -
      Real.exp (logConstant a α)*((a^2+1/4)/hY a (a^2)*leading α a (Real.log N))|≤C*waveScale α a (Real.log N)/N^2 := by
  obtain ⟨C,hC,H⟩:=det_uniform_normalized α A hα hA
  obtain ⟨l,u,hl,hu,HB⟩:=exp_constant_bounds α A hα hA.le
  refine ⟨u*C,by positivity,?_⟩
  filter_upwards [H] with n Hn a ha
  dsimp only
  let N:=anchor α n
  let P:=Real.exp (logConstant a α)
  let X:=N^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))
  let Y:=(a^2+1/4)/hY a (a^2)*leading α a (Real.log N)
  have hP:0<P:=Real.exp_pos _
  change |X-P*Y|≤_
  have E:X-P*Y=P*(X/P-Y):=by field_simp [hP.ne']
  rw [E,abs_mul,abs_of_pos hP]
  have H0:=Hn a ha
  change |X/P-Y|≤C*waveScale α a (Real.log N)/N^2 at H0
  have hnonneg:0≤C*waveScale α a (Real.log N)/N^2:=(abs_nonneg _).trans H0
  exact ((mul_le_mul_of_nonneg_left H0 hP.le).trans (mul_le_mul_of_nonneg_right (HB a ha).2 hnonneg)).trans_eq (by ring)
#print axioms actual_det_uniform
end Hilbert18DeterminantUniform
