import HilbertClosedConstantIntegral
import HilbertMellinRegularizedDerivative
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace HilbertClosedConstantMellinBounds
open HilbertStatement HilbertCriticalConstants HilbertClosedConstantIntegral HilbertMellinRegularizedDerivative
set_option maxHeartbeats 1200000

noncomputable def R0 (t:ℝ):ℝ:=ff t-(if t<1 then 1/8 else 0)

theorem near (t:ℝ) (ht:0<t) (ht1:t<1):|R0 t|≤6*t:=by
  have Hv:0≤v 0 t:=v_nonneg 0 t ht
  have Hv2:v 0 t≤2:=by simpa using v_small_bound 0 t ht ht1.le
  have HL:|LIntegrand 0 t|≤3/2:=by
    have H:=LIntegrand_small 0 t ht ht1 (by simp)
    norm_num [v0,exponent] at H
    exact H
  have Hexp:Real.exp (-t/2)≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have HE: R0 t=t*reg t:=by unfold R0 reg;field_simp [ht.ne']
  rw [HE,abs_mul,abs_of_pos ht,reg_eq t ht]
  rw [mul_comm (6:ℝ) t]
  apply mul_le_mul_of_nonneg_left _ ht.le
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (le_refl _)).trans ?_
  rw [abs_mul,abs_of_nonneg Hv,abs_of_nonneg (Real.exp_nonneg _),abs_of_nonneg (by positivity:0≤(1/2:ℝ)*(t*v 0 t^2))]
  have H1:=mul_le_mul_of_nonneg_left Hexp Hv
  have H2:t*v 0 t^2≤4:=by
    nlinarith [mul_le_mul_of_nonneg_right ht1.le (sq_nonneg (v 0 t)),sq_le_sq' (by linarith) Hv2]
  linarith

theorem tail (t:ℝ) (ht:1≤t):|R0 t|≤96*Real.exp (-t/2):=by
  have hp:0<t:=by linarith
  have hv:0≤v 0 t:=v_nonneg 0 t hp
  have Hpp:0≤pp t:=by unfold pp;positivity
  have Hpp2:pp t≤12*Real.exp (-t/2):=by
    have Ht:t≤2*Real.exp (t/2):=by linarith [Real.add_one_le_exp (t/2)]
    unfold pp
    calc
      _ ≤ t*(6*Real.exp (-t)):=mul_le_mul_of_nonneg_left (v_tail_bound 0 t ht) hp.le
      _ ≤ (2*Real.exp (t/2))*(6*Real.exp (-t)):=mul_le_mul_of_nonneg_right Ht (by positivity)
      _ = _:=by rw [show (2*Real.exp (t/2))*(6*Real.exp (-t))=12*(Real.exp (t/2)*Real.exp (-t)) by ring,← Real.exp_add];congr 2;ring
  have HA:0≤aa t:=by unfold aa;positivity
  have HA1:aa t≤1:=by
    unfold aa
    apply (inv_le_one₀ (show 0<2*Real.sinh (t/2) by positivity)).mpr
    linarith [Real.self_le_sinh_iff.mpr (show 0≤t/2 by linarith)]
  have HZ:0≤zz t:=Real.exp_nonneg _
  have HZ1:zz t≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have Hexp:0<Real.exp (-t/2):=Real.exp_pos _
  have Hexp1:Real.exp (-t/2)≤1:=Real.exp_le_one_iff.mpr (by linarith)
  rw [R0,if_neg (not_lt_of_ge ht),sub_zero,ff,abs_of_nonneg (by positivity)]
  have H1: (aa t+zz t)*pp t≤24*Real.exp (-t/2):=by
    have H:=mul_le_mul (show aa t+zz t≤2 by linarith) Hpp2 Hpp (by norm_num:0≤(2:ℝ))
    linarith
  have H2: (pp t)^2≤144*Real.exp (-t/2):=by
    have H:=sq_le_sq' (by linarith) Hpp2
    nlinarith [mul_le_mul_of_nonneg_left Hexp1 Hexp.le]
  linarith

#print axioms near
#print axioms tail
end HilbertClosedConstantMellinBounds
