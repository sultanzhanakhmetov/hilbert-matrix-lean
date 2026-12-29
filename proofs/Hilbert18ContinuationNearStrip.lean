import HilbertContinuationKernel
open Complex Set Filter
namespace Hilbert18ContinuationNearStrip
open HilbertContinuationKernel HilbertComplexHyperbolicBounds HilbertStatement
set_option maxHeartbeats 1800000

theorem near_V (w:ℂ) (t:ℝ) (R:ℝ)(hR:0≤R)(hw:‖w‖≤R) (ht:0<t) (ht1:t≤1):
    ‖V w t-V0 w‖≤(2+R^3*Real.exp R+R^2*Real.exp 2)*t:=by
  let d:=Real.exp (2*t)-1
  have hd:0<d:=(mul_pos (by norm_num:0<(2:ℝ)) ht).trans_le (denom_lower t ht)
  have hx:‖w*(t:ℂ)‖≤R*t:=by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht];exact mul_le_mul_of_nonneg_right hw ht.le
  have Hexp:Real.exp ‖w*(t:ℂ)‖≤Real.exp R:=Real.exp_le_exp.mpr (hx.trans (mul_le_of_le_one_right hR ht1))
  have Hrem:‖Complex.cosh (w*t)-1-(w*t)^2/2‖≤R^3*Real.exp R*t^3:=
    ((cosh_remainder _).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx 3) Hexp (Real.exp_pos _).le (by positivity))).trans_eq (by ring)
  have Hδ:=denom_delta t ht ht1
  have Hb:‖(v 0 t:ℂ)-(1/8:ℂ)‖≤2*t:=by
    rw [show (1/8:ℂ)=((1/8:ℝ):ℂ) by norm_num,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have H:=v_local_expansion 0 t ht ht1 (by simp)
    norm_num [v0,exponent] at H
    have E:v 0 t-1/8=(v 0 t-1/8*(1-t)) + (-1/8*t):=by ring
    rw [E]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonpos (by norm_num: (-1/8:ℝ)≤0),abs_of_pos ht]
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have HδC:‖1-2*(t:ℂ)/(d:ℂ)‖≤2*Real.exp 2*t:=by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Hδ.1]
    exact Hδ.2
  have Hterm:‖w^2/2*(1-2*(t:ℂ)/(d:ℂ))‖≤R^2*Real.exp 2*t:=by
    rw [norm_mul,norm_div,norm_pow]
    norm_num
    have Hnorm:‖w‖^2/2≤R^2/2:=by nlinarith [pow_le_pow_left₀ (norm_nonneg w) hw 2]
    exact (mul_le_mul Hnorm HδC (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have Herr:‖(-2:ℂ)*(Complex.cosh (w*t)-1-(w*t)^2/2)/((t:ℂ)*(d:ℂ))‖≤R^3*Real.exp R*t:=by
    rw [norm_div,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht,abs_of_pos hd]
    norm_num
    apply (div_le_iff₀ (mul_pos ht hd)).mpr
    have HD:2*t^2≤t*d:=by dsimp [d];simpa [pow_two,mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left (denom_lower t ht) ht.le
    nlinarith only [Hrem,mul_le_mul_of_nonneg_left HD (show 0≤R^3*Real.exp R*t by positivity)]
  have E:V w t-V0 w=((v 0 t:ℂ)-1/8)+w^2/2*(1-2*(t:ℂ)/(d:ℂ))+
      (-2:ℂ)*(Complex.cosh (w*t)-1-(w*t)^2/2)/((t:ℂ)*(d:ℂ)):=by
    unfold V V0 d
    field_simp [Complex.ofReal_ne_zero.mpr ht.ne',Complex.ofReal_ne_zero.mpr hd.ne']
    <;> ring
  rw [E]
  exact ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans ((add_le_add (add_le_add Hb Hterm) Herr).trans_eq (by ring))

theorem near_Vd (w:ℂ) (t:ℝ) (R:ℝ)(hR:0≤R)(hw:‖w‖≤R) (ht:0<t) (ht1:t≤1):
    ‖Vd w t+w‖≤(2*R*Real.exp 2+R^3*Real.exp R)*t:=by
  let d:=Real.exp (2*t)-1
  have hd:0<d:=(mul_pos (by norm_num:0<(2:ℝ)) ht).trans_le (denom_lower t ht)
  have hx:‖w*(t:ℂ)‖≤R*t:=by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht];exact mul_le_mul_of_nonneg_right hw ht.le
  have Hrem:‖Complex.sinh (w*t)-w*t‖≤R^3*Real.exp R*t^3:=
    ((sinh_remainder _).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx 3) (Real.exp_le_exp.mpr (hx.trans (mul_le_of_le_one_right hR ht1))) (Real.exp_pos _).le (by positivity))).trans_eq (by ring)
  have Hδ:=denom_delta t ht ht1
  have HδC:‖1-2*(t:ℂ)/(d:ℂ)‖≤2*Real.exp 2*t:=by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_div,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Hδ.1]
    exact Hδ.2
  have Hterm:‖w*(1-2*(t:ℂ)/(d:ℂ))‖≤2*R*Real.exp 2*t:=by
    rw [norm_mul]
    exact (mul_le_mul hw HδC (norm_nonneg _) hR).trans_eq (by ring)
  have H_err:‖(-2:ℂ)*(Complex.sinh (w*t)-w*t)/(d:ℂ)‖≤R^3*Real.exp R*t:=by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    norm_num
    apply (div_le_iff₀ hd).mpr
    have HH:t^2≤t:=by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
    have HH2:t^3≤t^2:=by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
    nlinarith only [Hrem,mul_le_mul_of_nonneg_left HH2 (show 0≤R^3*Real.exp R by positivity),
      mul_le_mul_of_nonneg_left (denom_lower t ht) (show 0≤R^3*Real.exp R*t by positivity)]
  rw [show Vd w t+w=w*(1-2*(t:ℂ)/(d:ℂ))+(-2:ℂ)*(Complex.sinh (w*t)-w*t)/(d:ℂ) by unfold Vd d;field_simp [Complex.ofReal_ne_zero.mpr hd.ne'];ring]
  exact (norm_add_le _ _).trans ((add_le_add Hterm H_err).trans_eq (by ring))

#print axioms near_V
#print axioms near_Vd
end Hilbert18ContinuationNearStrip
