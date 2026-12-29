import HilbertTransferDefectBound

open Filter Set
open scoped Topology
namespace HilbertWaveBasisIdentity
open HilbertWaveFrequency HilbertWaveMixed HilbertWaveSmooth HilbertInverseBasisBound HilbertAnalytic
set_option maxHeartbeats 1000000

theorem wave_polar (b a x : ℝ) (hx : 0<x) :
    mixed b a 0 0 x=((1/Real.sqrt x:ℝ):ℂ)*Complex.exp (((a*Real.log (x/b):ℝ):ℂ)*Complex.I) := by
  have E : (x:ℂ)^(-1/2:ℂ)=((1/Real.sqrt x:ℝ):ℂ) := by
    have H := HilbertRealResidual.zero_wave_eq_real b x hx
    have H' : mixed b 0 0 0 x=(x:ℂ)^(-1/2:ℂ) := by
      simp [mixed,expnt,jet,phase]
    rw [H'] at H
    rw [H,Real.sqrt_eq_rpow,show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg hx.le]
    simp [one_div]
  simp only [mixed,expnt,Nat.cast_zero,sub_zero,jet,pow_zero,one_mul,phase]
  rw [E,Complex.ofReal_mul]

theorem wave_real (b a x : ℝ) (hx : 0<x) :
    (mixed b a 0 0 x).re=trig false (Real.log (x/b)) a/Real.sqrt x := by
  rw [wave_polar b a x hx]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.mul_re,mul_zero,zero_mul,sub_zero,mul_one,add_zero,Real.exp_zero,one_mul,trig,Bool.false_eq_true,if_false]
  ring

theorem wave_imag_div (b a x : ℝ) (hx : 0<x) (ha : a≠0) :
    (mixed b a 0 0 x).im/a=trig true (Real.log (x/b)) a/Real.sqrt x := by
  rw [wave_polar b a x hx]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,mul_one,zero_add,Real.exp_zero,one_mul,trig,if_true]
  rw [HilbertAnalytic.divided_sine_eq a (Real.log (x/b)) ha]
  ring

#print axioms wave_polar
#print axioms wave_real
#print axioms wave_imag_div
end HilbertWaveBasisIdentity
