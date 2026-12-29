import HilbertAmplitudeMoments
import DualHahnMass
open Complex
namespace HilbertAmplitudePhase
open HilbertStatement HilbertWaveDensity
set_option maxHeartbeats 1000000

theorem reciprocal_arctan (a:ℝ) :
    ((1/2:ℂ)-(a:ℂ)*I)⁻¹ =
      ((Real.sqrt (a^2+1/4))⁻¹:ℝ) * Complex.exp ((Real.arctan (2*a):ℂ)*I) := by
  have hs : 0<Real.sqrt (a^2+1/4) := by positivity
  have hs2 : (Real.sqrt (a^2+1/4))^2=a^2+1/4 := Real.sq_sqrt (by positivity)
  have Hs : Real.sqrt (1+(2*a)^2)=2*Real.sqrt (a^2+1/4) := by
    rw [show 1+(2*a)^2=4*(a^2+1/4) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Real.sin_arctan,Real.cos_arctan,Hs]
  have hne : (1/2:ℂ)-(a:ℂ)*I≠0 := by intro h;have H:=congrArg Complex.re h;norm_num at H
  symm
  rw [show ((1/2:ℂ)-(a:ℂ)*I)⁻¹=1/((1/2:ℂ)-(a:ℂ)*I) by exact (one_div _).symm]
  apply (eq_div_iff hne).2
  set r := Real.sqrt (a^2+1/4)
  -- prove product by coordinates
  apply Complex.ext
  · simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
    field_simp [hs.ne']
    nlinarith
  · simp [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]
    field_simp [hs.ne']
    <;> ring

theorem gamma_inverse_phase (a:ℝ) (ha:0<a):
    (Gamma (1/2+(a:ℂ)*I))⁻¹ =
      ((‖Gamma (1/2+(a:ℂ)*I)‖)⁻¹:ℝ) *
      Complex.exp ((-(Complex.arg (Gamma (1/2+(a:ℂ)*I))):ℂ)*I) := by
  let z:=Gamma (1/2+(a:ℂ)*I)
  have E:=Complex.norm_mul_exp_arg_mul_I z
  change z⁻¹=(((‖z‖)⁻¹:ℝ):ℂ)*_
  rw [show (-(Complex.arg z):ℂ)*I=-((Complex.arg z:ℂ)*I) by push_cast;ring] -- likely rewrite order
  rw [Complex.exp_neg,Complex.ofReal_inv]
  calc
    z⁻¹ = ((‖z‖:ℂ)*Complex.exp ((Complex.arg z:ℂ)*I))⁻¹ := congrArg Inv.inv E.symm
    _ = _ := by exact (Commute.all _ _).mul_inv

#print axioms reciprocal_arctan
#print axioms gamma_inverse_phase
end HilbertAmplitudePhase
