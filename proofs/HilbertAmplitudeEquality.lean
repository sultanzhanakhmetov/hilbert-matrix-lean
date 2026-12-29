import HilbertAmplitudeScalar
import HilbertAmplitudePhase
open Complex Set MeasureTheory
namespace HilbertAmplitudeEquality
open HilbertStatement PositiveHilbertFactor HilbertAmplitudeSimplify HilbertAmplitudePhase
  HilbertAmplitudeScalar HilbertAmplitudeMoments HilbertRawAmplitude HilbertExplicitEvaluation HilbertWaveDensity
set_option maxHeartbeats 1000000

theorem pow_two_phase (a:ℝ) :
    (2:ℂ)^(2*(a:ℂ)*I)=Complex.exp (((a*Real.log 4:ℝ):ℂ)*I) := by
  rw [cpow_def_of_ne_zero (by norm_num : (2:ℂ)≠0)]
  rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,← Complex.ofReal_log (by norm_num:0≤(2:ℝ))]
  congr 1
  rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  push_cast
  ring

theorem B_phase (α a:ℝ) (ha:0<a) :
    B α a =
      (1/2:ℂ) * (((‖Gamma (1/2+(a:ℂ)*I)‖)⁻¹:ℝ):ℂ) *
        Complex.exp (((a*Real.log 4-Complex.arg (Gamma (1/2+(a:ℂ)*I)):ℝ):ℂ)*I) *
        (Gamma (α:ℂ)*Gamma ((a:ℂ)*I)) /
        ((Real.sqrt Real.pi:ℂ)*Gamma (((α-1/2:ℝ):ℂ)+(a:ℂ)*I)) := by
  rw [B_duplication α a ha,pow_two_phase]
  have E : (2*Gamma (1/2+(a:ℂ)*I))⁻¹ =
      (1/2:ℂ)*(Gamma (1/2+(a:ℂ)*I))⁻¹ := by
    rw [(Commute.all _ _).mul_inv,one_div]
  rw [div_eq_mul_inv (Complex.exp (((a*Real.log 4:ℝ):ℂ)*I)) (2*Gamma (1/2+(a:ℂ)*I))]
  rw [E,gamma_inverse_phase a ha]
  rw [show (((a*Real.log 4-Complex.arg (Gamma (1/2+(a:ℂ)*I)):ℝ):ℂ)*I)=
    (((a*Real.log 4:ℝ):ℂ)*I)+((-(Complex.arg (Gamma (1/2+(a:ℂ)*I))):ℂ)*I) by push_cast;ring,Complex.exp_add]
  ring

theorem amplitude_eq (a α:ℝ) (ha:0<a) :
    rawAmplitude a α=complexAmplitude α a (Real.cosh (Real.pi*a)) := by
  let K:=a^2+1/4
  let h:=hY a (a^2)
  let g:=‖Gamma (1/2+(a:ℂ)*I)‖
  let r:=Real.sqrt K
  let s:=Real.sqrt (hX a a)
  let J0:=J a (α-1/2)
  let L0:=Lstar a (Real.cosh (Real.pi*a))
  let m:=∫ t in Ioi (0:ℝ),v a t*Real.exp (-t/2)
  let t:=∫ t in Ioi (0:ℝ),v a t*Real.sin (a*t)
  let p:=a*Real.log 4-Complex.arg (Gamma (1/2+(a:ℂ)*I))
  let u:=Real.arctan (2*a)
  let G:=Gamma (α:ℂ)*Gamma ((a:ℂ)*I)
  let D:=(Real.sqrt Real.pi:ℂ)*Gamma (((α-1/2:ℝ):ℂ)+(a:ℂ)*I)
  let R:=G/D
  let P:=Real.sqrt (2*a*Real.cosh (Real.pi*a)/HilbertStatement.tanh (Real.pi*a))/Real.pi
  have Hsc : K/h*s*g⁻¹*r⁻¹=P:=scalar a ha
  unfold rawAmplitude continuousAmplitude
  rw [B_phase α a ha,negative_moment,exp_positive_fourier a ha,reciprocal_arctan]
  unfold complexAmplitude Aref thetaRef L
  change ((2*K*Real.exp (L0+J0)/h:ℝ):ℂ) *
     ((1/2:ℂ)*(g⁻¹:ℝ)*Complex.exp ((p:ℂ)*I)*G/D) *
     ((Real.exp m:ℂ)*((s:ℂ)*Complex.exp ((t:ℂ)*I))*(((r⁻¹:ℝ):ℂ)*Complex.exp ((u:ℂ)*I))) =
     ((P*Real.exp (L0+m):ℝ):ℂ)*Complex.exp (((p+u+t:ℝ):ℂ)*I)*(Real.exp J0:ℂ)*G/D
  rw [Real.exp_add L0 J0,Real.exp_add L0 m,
      show (((p+u+t:ℝ):ℂ)*I)=(p:ℂ)*I+(u:ℂ)*I+(t:ℂ)*I by push_cast;ring,Complex.exp_add,Complex.exp_add]
  have HscC := congrArg (fun x:ℝ=>(x:ℂ)) Hsc
  push_cast at HscC ⊢
  simp only [div_eq_mul_inv] at *
  linear_combination (Complex.exp ((p:ℂ)*I)*Complex.exp ((u:ℂ)*I)*Complex.exp ((t:ℂ)*I)*
     Complex.exp (L0:ℂ)*Complex.exp (J0:ℂ)*Complex.exp (m:ℂ)*G*D⁻¹)*HscC

#print axioms pow_two_phase
#print axioms B_phase
#print axioms amplitude_eq
end HilbertAmplitudeEquality
