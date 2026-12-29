import HilbertWaveBasisIdentity

open Filter Set
open scoped Topology
namespace HilbertBasisResidual
open HilbertWaveFrequency HilbertWaveMixed HilbertWaveBasisIdentity HilbertMixedDefect HilbertRealResidual HilbertTransferDefectBound HilbertInverseBasisBound
set_option maxHeartbeats 1000000

noncomputable def u (d : Bool) (b a x : ℝ) : ℝ := trig d (Real.log (x/b)) a/Real.sqrt x

theorem real_residual_eq (b a σ X : ℝ) (hX : 2≤X) :
    reResidual b σ X a =
      ((X+1/2)^2-σ^2)*(u false b a X-u false b a (X+1))+
      ((X-1/2)^2-σ^2)*(u false b a X-u false b a (X-1))-
      (a^2+1/4)*u false b a X := by
  unfold reResidual defect
  dsimp
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [wave_real b a X (by linarith),wave_real b a (X+1) (by linarith),wave_real b a (X-1) (by linarith)]
  rfl

theorem divided_residual_eq_nonzero (b a σ X : ℝ) (hX : 2≤X) (ha : a≠0) :
    divResidual b σ X a =
      ((X+1/2)^2-σ^2)*(u true b a X-u true b a (X+1))+
      ((X-1/2)^2-σ^2)*(u true b a X-u true b a (X-1))-
      (a^2+1/4)*u true b a X := by
  rw [divResidual_eq b a σ X hX ha]
  unfold defect
  dsimp
  simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  rw [show ((((X+1/2)^2-σ^2)*( (mixed b a 0 0 X).im-(mixed b a 0 0 (X+1)).im)+
      ((X-1/2)^2-σ^2)*((mixed b a 0 0 X).im-(mixed b a 0 0 (X-1)).im)-
      (a^2+1/4)*(mixed b a 0 0 X).im)/a)=
      ((X+1/2)^2-σ^2)*((mixed b a 0 0 X).im/a-(mixed b a 0 0 (X+1)).im/a)+
      ((X-1/2)^2-σ^2)*((mixed b a 0 0 X).im/a-(mixed b a 0 0 (X-1)).im/a)-
      (a^2+1/4)*((mixed b a 0 0 X).im/a) by ring]
  rw [wave_imag_div b a X (by linarith) ha,wave_imag_div b a (X+1) (by linarith) ha,wave_imag_div b a (X-1) (by linarith) ha]
  rfl

theorem divided_residual_eq (b a σ X : ℝ) (hX : 2≤X) :
    divResidual b σ X a =
      ((X+1/2)^2-σ^2)*(u true b a X-u true b a (X+1))+
      ((X-1/2)^2-σ^2)*(u true b a X-u true b a (X-1))-
      (a^2+1/4)*u true b a X := by
  let f := divResidual b σ X
  let g := fun a : ℝ =>
      ((X+1/2)^2-σ^2)*(u true b a X-u true b a (X+1))+
      ((X-1/2)^2-σ^2)*(u true b a X-u true b a (X-1))-
      (a^2+1/4)*u true b a X
  have hf : Continuous f := (HilbertResidualSmooth.divResidual_smooth b σ X).continuous
  have hu (x : ℝ) : Continuous (fun z => u true b z x) := (trig_smooth true (Real.log (x/b))).continuous.div_const _
  have hg : Continuous g := ((continuous_const.mul ((hu X).sub (hu (X+1)))).add
    (continuous_const.mul ((hu X).sub (hu (X-1))))).sub (((continuous_id.pow 2).add continuous_const).mul (hu X))
  have Hclosed : IsClosed {a : ℝ | f a=g a} := isClosed_eq hf hg
  have HD : ({0}ᶜ : Set ℝ) ⊆ {a : ℝ | f a=g a} := by
    intro z hz
    exact divided_residual_eq_nonzero b z σ X hX (by simpa using hz)
  have HH := closure_minimal HD Hclosed
  rw [(dense_compl_singleton (0:ℝ)).closure_eq] at HH
  exact HH (mem_univ a)

#print axioms divided_residual_eq
#print axioms real_residual_eq
#print axioms divided_residual_eq_nonzero
end HilbertBasisResidual
