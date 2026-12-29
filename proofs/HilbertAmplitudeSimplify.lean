import HilbertAmplitudeMoments
import DualHahnMass
open Complex Set MeasureTheory
open scoped Topology
namespace HilbertAmplitudeSimplify
open HilbertStatement PositiveHilbertFactor HilbertAmplitudeMoments HilbertWaveDensity HilbertRawAmplitude HilbertExplicitEvaluation HilbertRealFourierConv ScalarFourierConvolution OneSidedOperators OneSidedWeightedKernel HilbertNegativeEigen
set_option maxHeartbeats 1000000

theorem h_at_a (a:ℝ) (ha:0<a) :
    hY a (a^2)=Real.pi*(a^2+1/4)*HilbertStatement.tanh (Real.pi*a)/(2*a) := by
  unfold hY
  rw [Real.sqrt_sq ha.le]
  unfold hX
  rw [sub_self,show sd 0=c by simp [sd],sd,if_neg (by linarith : a+a≠0)]
  unfold c HilbertStatement.tanh
  rw [show Real.pi/2*(a+a)=Real.pi*a by ring]
  ring

theorem exp_positive_fourier (a:ℝ) (ha:0<a) :
    Complex.exp (transform (vp a) a) =
      (Real.sqrt (hX a a):ℂ)*Complex.exp ((((∫ t in Ioi (0:ℝ),v a t*Real.sin (a*t)):ℝ):ℂ)*I) := by
  conv_lhs => rw [← Complex.re_add_im (transform (vp a) a),vp_re a a ha,vp_im a a,Complex.exp_add,← Complex.ofReal_exp]
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (hX_pos a a)]
  ring_nf

theorem B_duplication (α a:ℝ) (ha:0<a) :
    B α a =
      (2:ℂ)^(2*(a:ℂ)*I) / (2*Gamma ((1/2:ℂ)+(a:ℂ)*I)) *
      (Gamma (α:ℂ)*Gamma ((a:ℂ)*I)) /
        ((Real.sqrt Real.pi:ℂ)*Gamma (((α-1/2:ℝ):ℂ)+(a:ℂ)*I)) := by
  have hG := gamma_shift_ne (1/2) a ha.ne'
  have hG' := gamma_shift_ne (α-1/2) a ha.ne'
  have H := Gamma_mul_Gamma_add_half ((a:ℂ)*I)
  rw [show (a:ℂ)*I+1/2=1/2+(a:ℂ)*I by ring,show 2*((a:ℂ)*I)=2*(a:ℂ)*I by ring] at H
  have Htwo : (2:ℂ)^(1-2*(a:ℂ)*I)*(2:ℂ)^(2*(a:ℂ)*I)=2 := by
    rw [← cpow_add _ _ (by norm_num : (2:ℂ)≠0),sub_add_cancel,cpow_one]
  have H' : Gamma ((a:ℂ)*I)*Gamma (1/2+(a:ℂ)*I)*(2:ℂ)^(2*(a:ℂ)*I)=
    2*Gamma (2*(a:ℂ)*I)*(Real.sqrt Real.pi:ℂ) := by
    rw [H]
    calc
      _ = Gamma (2*(a:ℂ)*I)*(Real.sqrt Real.pi:ℂ)*
        ((2:ℂ)^(1-2*(a:ℂ)*I)*(2:ℂ)^(2*(a:ℂ)*I)) := by ac_rfl
      _ = _ := by rw [Htwo];ring
  unfold B
  rw [show ((2*a:ℝ):ℂ)*I=2*(a:ℂ)*I by push_cast;ring]
  have hS : (Real.sqrt Real.pi:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG0 : Gamma ((1/2:ℂ)+(a:ℂ)*I)≠0 := by convert hG using 2 <;> norm_num
  set g := Gamma ((1/2:ℂ)+(a:ℂ)*I)
  set b := Gamma (((α-1/2:ℝ):ℂ)+(a:ℂ)*I)
  set u := Gamma (2*(a:ℂ)*I)
  set w := Gamma ((a:ℂ)*I)
  set z := Gamma (α:ℂ)
  field_simp [hG0,hG',hS]
  linear_combination -z*H' 

#print axioms h_at_a
#print axioms exp_positive_fourier
#print axioms B_duplication
end HilbertAmplitudeSimplify
