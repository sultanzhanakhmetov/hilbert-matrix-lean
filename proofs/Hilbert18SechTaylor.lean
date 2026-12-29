import Hilbert18EigenLipschitz
import Mathlib.Analysis.Complex.Exponential
open Finset
namespace Hilbert18SechTaylor
open Hilbert18EigenLipschitz
set_option maxHeartbeats 900000

theorem cosh_quartic (z:ℝ)(hz:|z|≤1):
    |Real.cosh z-(1+z^2/2+z^4/24)|≤z^6:=by
  have H1:=Real.exp_bound hz (n:=6) (by decide)
  have H2:=Real.exp_bound (x:=-z) (by simpa using hz) (n:=6) (by decide)
  norm_num [Finset.sum_range_succ] at H1 H2
  let P:=1+z+z^2/2+z^3/6+z^4/24+z^5/120
  let Q:=1-z+z^2/2-z^3/6+z^4/24-z^5/120
  have H1':|Real.exp z-P|≤z^6*(7/4320):=by
    convert H1 using 1
    rw [← abs_pow,abs_of_nonneg (by positivity :0≤z^6)]
  have H2':|Real.exp (-z)-Q|≤z^6*(7/4320):=by
    convert H2 using 1
    · unfold Q;congr 1;ring
    · rw [← abs_pow,abs_of_nonneg (by positivity :0≤z^6)]
  rw [Real.cosh_eq,show (Real.exp z+Real.exp (-z))/2-(1+z^2/2+z^4/24)=(Real.exp z-P+(Real.exp (-z)-Q))/2 by unfold P Q;ring,abs_div,abs_of_pos (by norm_num:0<(2:ℝ))]
  apply (div_le_iff₀ (by norm_num:0<(2:ℝ))).mpr
  exact (abs_add_le _ _).trans (by nlinarith [H1',H2',pow_nonneg (abs_nonneg z) 6,show 0≤z^6 by positivity])

theorem sech_quartic (z:ℝ)(hz:|z|≤1):
    |1/Real.cosh z-(1-z^2/2+5*z^4/24)|≤3*z^6:=by
  let P:=1-z^2/2+5*z^4/24
  let Q:=1+z^2/2+z^4/24
  have hq:=cosh_quartic z hz
  have hz2:z^2≤1:=by nlinarith [(abs_le.mp hz).1,(abs_le.mp hz).2,sq_nonneg z,mul_self_le_mul_self (abs_nonneg z) hz,sq_abs z]
  have hz4:z^4≤1:=by nlinarith [mul_le_mul hz2 hz2 (sq_nonneg z) (by norm_num:0≤(1:ℝ))]
  have HP:|P|≤2:=by
    apply abs_le.mpr
    unfold P
    constructor <;> nlinarith [sq_nonneg z,show 0≤z^4 by positivity]
  have HR:|1-P*Q|≤z^6:=by
    have E:1-P*Q= -(z^6/12+5*z^8/576):=by unfold P Q;ring
    rw [E,abs_neg,abs_of_nonneg (by positivity)]
    have H8:z^8≤z^6:=by nlinarith [mul_le_mul_of_nonneg_right hz2 (show 0≤z^6 by positivity)]
    nlinarith [show 0≤z^6 by positivity]
  have HE:|1-P*Real.cosh z|≤3*z^6:=by
    rw [show 1-P*Real.cosh z=(1-P*Q)-P*(Real.cosh z-Q) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have HM:=mul_le_mul HP hq (abs_nonneg _) (by norm_num:0≤(2:ℝ))
    linarith
  have hp:0<Real.cosh z:=Real.cosh_pos _
  change |1/Real.cosh z-P|≤_
  rw [show 1/Real.cosh z-P=(1-P*Real.cosh z)/Real.cosh z by field_simp [hp.ne'],abs_div,abs_of_pos hp]
  exact (div_le_self (abs_nonneg _) (Real.one_le_cosh _)).trans HE

theorem eigen_quartic (a:ℝ)(ha:|Real.pi*a|≤1):
    |eigen a-(Real.pi-Real.pi^3*a^2/2+5*Real.pi^5*a^4/24)|≤3*Real.pi^7*a^6:=by
  have H:=sech_quartic (Real.pi*a) ha
  unfold eigen
  rw [show Real.pi/Real.cosh (Real.pi*a)-(Real.pi-Real.pi^3*a^2/2+5*Real.pi^5*a^4/24)=Real.pi*(1/Real.cosh (Real.pi*a)-(1-(Real.pi*a)^2/2+5*(Real.pi*a)^4/24)) by ring,abs_mul,abs_of_pos Real.pi_pos]
  exact (mul_le_mul_of_nonneg_left H Real.pi_pos.le).trans_eq (by ring)

#print axioms cosh_quartic
#print axioms sech_quartic
#print axioms eigen_quartic
end Hilbert18SechTaylor
