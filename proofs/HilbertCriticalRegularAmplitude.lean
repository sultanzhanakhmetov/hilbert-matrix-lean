import HilbertWaveDensity
import HilbertWaveFrequency
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertCriticalRegularAmplitude
open HilbertWaveDensity HilbertWaveFrequency
set_option maxHeartbeats 1500000

noncomputable def A (α x:ℝ):ℂ :=
    Gamma (α:ℂ)*Gamma (1+((2*x:ℝ):ℂ)*I)/(Gamma ((1/2:ℂ)+(x:ℂ)*I)^2*Gamma (((α-1/2:ℝ):ℂ)+(x:ℂ)*I))
noncomputable def G (α:ℝ):ℝ := Real.Gamma α/(Real.pi*Real.Gamma (α-1/2))
noncomputable def ψ (b:ℝ):ℝ := deriv Real.Gamma b/Real.Gamma b

theorem A_eq (α x:ℝ) (hx:x≠0) : A α x=((2*x:ℝ):ℂ)*I*B α x := by
  unfold A B
  rw [add_comm (1:ℂ),Gamma_add_one _ (by
    exact mul_ne_zero (ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hx)) I_ne_zero)]
  ring

theorem A_zero (α:ℝ) : A α 0=(G α:ℂ) := by
  unfold A G
  simp only [mul_zero,ofReal_zero,zero_mul,add_zero,Gamma_one,mul_one]
  have HG : Gamma (1/2:ℂ)=(Real.sqrt Real.pi:ℂ) := by
    rw [Gamma_one_half_eq,Real.sqrt_eq_rpow]
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast;ring,← ofReal_cpow Real.pi_pos.le]
  rw [HG,← ofReal_pow,Real.sq_sqrt Real.pi_pos.le,Gamma_ofReal,Gamma_ofReal]
  push_cast
  rfl

theorem line_gamma_deriv (b k x:ℝ) (hb:0<b) :
    HasDerivAt (fun t:ℝ=>Gamma ((b:ℂ)+(k*t:ℝ)*I))
      (deriv Gamma ((b:ℂ)+(k*x:ℝ)*I)*(k:ℂ)*I) x := by
  have HG : DifferentiableAt ℂ Gamma ((b:ℂ)+(k*x:ℝ)*I) := by
    apply differentiableAt_Gamma
    intro m hm
    have H:=congrArg Complex.re hm
    simp at H
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have HD : HasDerivAt (fun t:ℝ=>((b:ℂ)+(k*t:ℝ)*I)) ((k:ℂ)*I) x := by
    convert (((ofReal_hasDeriv x).const_mul (k:ℂ)).mul_const I).const_add (b:ℂ) using 1 <;> simp [Complex.ofReal_mul]
  exact (HG.hasDerivAt.scomp x HD).congr_deriv (by rw [smul_eq_mul];ring)

theorem A_diff (α:ℝ) (hα:1/2<α) : Differentiable ℝ (A α) := by
  intro x
  unfold A
  have H1 := (line_gamma_deriv 1 2 x (by norm_num)).differentiableAt
  have H2 := (line_gamma_deriv (1/2) 1 x (by norm_num)).differentiableAt
  have H3 := (line_gamma_deriv (α-1/2) 1 x (by linarith)).differentiableAt
  simp only [ofReal_one,one_mul] at H1 H2 H3
  norm_num at H2
  apply (H1.const_mul (Gamma (α:ℂ))).div ((H2.pow 2).mul H3)
  exact mul_ne_zero (pow_ne_zero _ (Gamma_ne_zero_of_re_pos (by norm_num))) (Gamma_ne_zero_of_re_pos (by simp;linarith))

#print axioms A_eq
#print axioms A_zero
#print axioms line_gamma_deriv
#print axioms A_diff
end HilbertCriticalRegularAmplitude
