import Hilbert18AmplitudeIntegralBounds
import Hilbert18AmplitudeContinuous
open Set Filter MeasureTheory
namespace Hilbert18AmplitudeMomentQuad
open HilbertStatement Hilbert18AmplitudeIntegralBounds HilbertNegativeEigen HilbertAmplitudeMoments
set_option maxHeartbeats 700000

theorem v_bound6 (a t:ℝ)(ha:0≤a)(ha1:a≤1)(ht:0<t):
    0≤v a t ∧ v a t≤6:=by
  refine ⟨v_nonneg a t ht,?_⟩
  by_cases hh:1≤t
  · exact (v_tail_bound a t hh).trans (by nlinarith [Real.exp_le_one_iff.mpr (show -t≤0 by linarith)])
  · exact (v_small_bound a t ht (le_of_not_ge hh)).trans (by nlinarith [mul_le_mul_of_nonneg_right ha1 ha])

theorem q_quad (a:ℝ)(ha:0≤a)(ha1:a≤1):
    |Qv a-Qv 0|≤48*Real.exp 1*a^2:=by
  unfold Qv
  rw [← mul_sub,← integral_sub (Qv_integrable a) (Qv_integrable 0),abs_mul,abs_of_pos (by norm_num :0<(1/2:ℝ))]
  have Hc:IntegrableOn (fun t:ℝ=>48*Real.exp 1*a^2*Real.exp (-t/2)) (Ioi 0):=by
    have H:=integrableOn_exp_mul_Ioi (show -(1/2:ℝ)<0 by norm_num) 0
    have E:(fun t:ℝ=>48*Real.exp 1*a^2*Real.exp (-t/2))=(fun t:ℝ=>48*Real.exp 1*a^2*Real.exp (-(1/2:ℝ)*t)):=by
      funext t;congr 2 <;> ring
    rw [E]
    exact H.const_mul _
  have Hle:∀ᵐ t∂volume.restrict (Ioi (0:ℝ)),‖(fun t=>t*(v a t)^2) t-(fun t=>t*(v 0 t)^2) t‖≤48*Real.exp 1*a^2*Real.exp (-t/2):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0<t at ht
    obtain ⟨hva,hva'⟩:=v_bound6 a t ha ha1 ht
    obtain ⟨hv0,hv0'⟩:=v_bound6 0 t (by norm_num) (by norm_num) ht
    have Hs:|v a t+v 0 t|≤12:=by rw [abs_of_nonneg (by positivity)];linarith
    rw [show t*v a t^2-t*v 0 t^2=t*(v a t-v 0 t)*(v a t+v 0 t) by ring,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos ht]
    have Hprod:=mul_le_mul (mul_le_mul_of_nonneg_left (diff_bound_all a t ht) ht.le) Hs (abs_nonneg _) (by positivity)
    refine Hprod.trans ?_
    have Ht:t*Real.exp (-t)≤2*Real.exp (-t/2):=by
      have Ht1:t≤2*Real.exp (t/2):=by linarith [Real.add_one_le_exp (t/2)]
      calc
        _ ≤ (2*Real.exp (t/2))*Real.exp (-t):=mul_le_mul_of_nonneg_right Ht1 (Real.exp_nonneg _)
        _ = _:=by rw [mul_assoc,← Real.exp_add];congr 2;ring
    nlinarith [mul_le_mul_of_nonneg_left Ht (show 0≤24*Real.exp 1*a^2 by positivity)]
  have H:=norm_integral_le_of_norm_le Hc Hle
  rw [Real.norm_eq_abs,integral_const_mul] at H
  have E:(∫ t in Ioi (0:ℝ),Real.exp (-t/2))=2:=by
    rw [show (fun t:ℝ=>Real.exp (-t/2))=(fun t=>Real.exp (-(1/2:ℝ)*t)) by funext t;congr 1;ring]
    rw [integral_exp_mul_Ioi (by norm_num : -(1/2:ℝ)<0)]
    norm_num
  rw [E] at H
  linarith

theorem j_quad (a b:ℝ)(hb:0≤b):
    |J a b-J 0 b|≤4*(b+1)*Real.exp 1*a^2:=by
  unfold J
  rw [← integral_sub (J_integrable a b hb) (J_integrable 0 b hb)]
  have Hc:IntegrableOn (fun t:ℝ=>4*(b+1)*Real.exp 1*a^2*Real.exp (-t)) (Ioi 0):=(integrableOn_exp_neg_Ioi 0).const_mul _
  have Hle:∀ᵐ t∂volume.restrict (Ioi (0:ℝ)),‖v a t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))-v 0 t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))‖≤4*(b+1)*Real.exp 1*a^2*Real.exp (-t):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0<t at ht
    rw [show v a t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))-v 0 t*(Real.exp (-b*t)-1)/(1-Real.exp (-t))=(v a t-v 0 t)*((Real.exp (-b*t)-1)/(1-Real.exp (-t))) by ring,Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (diff_bound_all a t ht) (shift_kernel_bound b t hb ht) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have H:=norm_integral_le_of_norm_le Hc Hle
  rw [Real.norm_eq_abs,integral_const_mul,integral_exp_neg_Ioi] at H
  simpa using H

#print axioms v_bound6
#print axioms q_quad
#print axioms j_quad
end Hilbert18AmplitudeMomentQuad
