import Hilbert18BarnesComplexCoeff
import Hilbert18BarnesStrip
open Complex Set Filter
namespace Hilbert18BarnesComplexRealEq
open Hilbert18HurwitzComplexAnalytic Hilbert18BarnesComplexCoeff Hilbert18BarnesStrip Hilbert18HurwitzComplexReal Hilbert18BarnesAlgebra HilbertContinuationLog
set_option maxHeartbeats 1000000

theorem S_real(d:ℝ)(hd:0<d):S (d:ℂ)=(Real.sin (Real.pi/2*d)/d:ℝ):=by
  rw [S_eq _ (ofReal_ne_zero.mpr hd.ne')]
  push_cast
  rfl

theorem N_real(d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b):
    N (d:ℂ) b=(evenLog d b-Real.log ((1-Real.cos (Real.pi*d))/d^2)/4:ℝ):=by
  unfold N evenLog
  have E1:PLc (5/2+(d:ℂ))=(PL (5/2+d):ℂ):=by simpa only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one] using PLc_real (5/2+d) (by linarith)
  have E2:PLc (5/2-(d:ℂ))=(PL (5/2-d):ℂ):=by simpa only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one] using PLc_real (5/2-d) (by linarith)
  have E3:PLc ((b:ℂ)+1/2)=(PL (b+1/2):ℂ):=by simpa only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one] using PLc_real (b+1/2) (by linarith)
  have E4:PLc ((b:ℂ)+3/2)=(PL (b+3/2):ℂ):=by simpa only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one] using PLc_real (b+3/2) (by linarith)
  have E5:PLc ((b:ℂ)+2+(d:ℂ))=(PL (b+2+d):ℂ):=by simpa only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one] using PLc_real (b+2+d) (by linarith)
  have E6:PLc ((b:ℂ)+2-(d:ℂ))=(PL (b+2-d):ℂ):=by simpa only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one] using PLc_real (b+2-d) (by linarith)
  have E7:PLc (2+(d:ℂ))=(PL (2+d):ℂ):=by simpa only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one] using PLc_real (2+d) (by linarith)
  have E8:PLc (2-(d:ℂ))=(PL (2-d):ℂ):=by simpa only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one] using PLc_real (2-d) (by linarith)
  have E9:LB (2+(d:ℂ))=(Hilbert18BarnesReal.barnesLog (2+d):ℂ):=by simpa only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_ofNat] using LB_real (2+d) (by linarith)
  have E10:LB (2-(d:ℂ))=(Hilbert18BarnesReal.barnesLog (2-d):ℂ):=by simpa only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_ofNat] using LB_real (2-d) (by linarith)
  push_cast
  rw [E1,E2,E3,E4,E5,E6,E7,E8,E9,E10]
  rw [show (1:ℂ)=((1:ℝ):ℂ) by norm_num,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,PLc_real 1 (by norm_num),PLc_real 2 (by norm_num)]
  rw [← Complex.ofReal_div,PLc_real _ (by norm_num)]
  have E:PLc (3/↑(2:ℝ))=↑(PL (3/2)):=by simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using PLc_real (3/2) (by norm_num)
  rw [E]
  push_cast
  ring

theorem log_S_real(d:ℝ)(hd:0<d)(hd2:d<2):
    Complex.log (S (d:ℂ))/2+(Real.log 2:ℂ)/4=(Real.log ((1-Real.cos (Real.pi*d))/d^2)/4:ℝ):=by
  have hs:0<Real.sin (Real.pi/2*d)/d:=div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])) hd
  have H:(1-Real.cos (Real.pi*d))/d^2=2*(Real.sin (Real.pi/2*d)/d)^2:=by
    rw [show Real.pi*d=2*(Real.pi/2*d) by ring,Real.cos_two_mul]
    field_simp [hd.ne']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*d/2)]
  rw [S_real d hd,← Complex.ofReal_log hs.le,H,Real.log_mul (by norm_num) (pow_ne_zero 2 hs.ne'),Real.log_pow]
  push_cast
  ring

theorem evenC_real(d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b):
    evenC (d:ℂ) b=(Real.exp (evenLog d b):ℂ):=by
  unfold evenC
  rw [N_real d b hd hd2 hb,add_assoc,log_S_real d hd hd2]
  push_cast
  rw [sub_add_cancel,← Complex.ofReal_exp]

theorem CregB_real(d α:ℝ)(hd:0<d)(hd1:d<1)(hα:1/2≤α):
    CregB α (d:ℂ)=(d*HilbertBelowMain.C d α:ℝ):=by
  let b:=α-1/2
  have hb:0≤b:=by dsimp [b];linarith
  have hd2:d<2:=by linarith
  unfold CregB
  change evenC (d:ℂ) b*Complex.exp (3*(d:ℂ)*(Real.log 2:ℂ))*Gamma (1+(d:ℂ))^2*
    (Gamma (1/2+(d:ℂ)))⁻¹^2*(Gamma ((b:ℂ)+d))⁻¹=_
  rw [evenC_real d b hd hd2 hb,Hilbert18BarnesActualC.C_closed d α hd hd1 hα]
  change _=((d*Real.exp (coeffLog d b):ℝ):ℂ)
  rw [show (3:ℂ)*(d:ℂ)*(Real.log 2:ℂ)=((3*d*Real.log 2:ℝ):ℂ) by push_cast;ring,← Complex.ofReal_exp,
    show (1:ℂ)+(d:ℂ)=((1+d:ℝ):ℂ) by push_cast;ring,
    show (1/2:ℂ)+(d:ℂ)=((1/2+d:ℝ):ℂ) by push_cast;ring,
    ← Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal]
  rw [← Complex.ofReal_pow,← Complex.ofReal_inv,← Complex.ofReal_pow,← Complex.ofReal_inv]
  simp only [← Complex.ofReal_mul,Complex.ofReal_inj]
  unfold coeffLog
  rw [Real.exp_sub,Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_add,
    Real.exp_log (Real.Gamma_pos_of_pos (by positivity)),Real.exp_log (Real.Gamma_pos_of_pos hd),
    Real.exp_log (Real.Gamma_pos_of_pos (by positivity)),show Real.exp (2*Real.log (Real.Gamma (1/2+d)))=Real.exp (Real.log (Real.Gamma (1/2+d))+Real.log (Real.Gamma (1/2+d))) by congr 1 <;> ring,Real.exp_add,
    Real.exp_log (Real.Gamma_pos_of_pos (show 0<1/2+d by positivity))]
  rw [show 1+d=d+1 by ring,Real.Gamma_add_one hd.ne']
  field_simp [(Real.Gamma_pos_of_pos hd).ne',
    (Real.Gamma_pos_of_pos (show 0<1/2+d by positivity)).ne',
    (Real.Gamma_pos_of_pos (show 0<b+d by positivity)).ne']
  <;> ring

#print axioms S_real
#print axioms N_real
#print axioms log_S_real
#print axioms evenC_real
#print axioms CregB_real
end Hilbert18BarnesComplexRealEq
