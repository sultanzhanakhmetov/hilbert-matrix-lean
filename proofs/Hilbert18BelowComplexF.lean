import Hilbert18BelowComplexLinear
open Complex Set Filter MeasureTheory
namespace Hilbert18BelowComplexF
open Hilbert18BelowComplexKernel Hilbert18BelowComplexNear Hilbert18BelowComplexLinear
open HilbertContinuationIntegralDefinitions HilbertContinuationLinearBounds
set_option maxHeartbeats 1700000
noncomputable def F (b:ℝ)(z:ℂ)(t:ℝ):ℂ :=Hilbert18BelowComplexLinear.L z t+W z t*jmul b t+(t:ℂ)/2*(W z t)^2
noncomputable def Fd (b:ℝ)(z:ℂ)(t:ℝ):ℂ :=Hilbert18BelowComplexLinear.Ld z t+Wd z t*jmul b t+(t:ℂ)*W z t*Wd z t
noncomputable def NC(b R M:ℝ):ℝ:=A R M+(1+R^2)*Real.exp 1+(A R M+(1+R^2))*2*(b+1)+(A R M+(1+R^2))^2/2
noncomputable def NDC(b R M:ℝ):ℝ:=B R+R*Real.exp 1+(B R+R)*2*(b+1)+(A R M+(1+R^2))*(B R+R)
noncomputable def P:ℝ:=3/(1-Real.exp (-1))
noncomputable def TC(b:ℝ):ℝ:=P+P*2*(b+1)+P^2
theorem F_deriv(b:ℝ)(z:ℂ)(t:ℝ)(ht:0<t):HasDerivAt (fun z=>F b z t) (Fd b z t) z:=by
  have H:=W_deriv z t ht
  have HG:=HilbertContinuationIntegralDefinitions.V0_deriv z
  change HasDerivAt W0 (-z) z at HG
  unfold F Fd Hilbert18BelowComplexLinear.L Hilbert18BelowComplexLinear.Ld
  convert (((H.div_const (G t:ℂ)).sub (HG.mul_const (cut t:ℂ))).add (H.mul_const (jmul b t:ℂ))).add ((H.pow 2).const_mul ((t:ℂ)/2)) using 1 <;> ring
theorem F_near(b R M:ℝ)(z:ℂ)(t:ℝ)(hb:0≤b)(hR:0≤R)(hM:0≤M)(hz:‖z‖≤R)(ht:0<t)(ht1:t<1)
    (HM:∀ t∈Icc (0:ℝ) 1,|HilbertBelowKernel.w 1 t-1/8|≤M*t):
    ‖F b z t‖≤NC b R M ∧ ‖Fd b z t‖≤NDC b R M:=by
  have H1:=Hilbert18BelowComplexLinear.L_near z t R M hR hz ht ht1 hM HM
  have H2:=W_near_norm z t R M hR hz ht ht1.le hM HM
  have H3:=Hilbert18BelowComplexLinear.Ld_near z t R hR hz ht ht1
  have H4:=Wd_near_norm z t R hR hz ht ht1.le
  have HJ:‖(jmul b t:ℂ)‖≤2*(b+1):=by rw [Complex.norm_real,Real.norm_eq_abs];exact HilbertStatement.shift_kernel_bound b t hb ht
  have HA:0≤A R M+(1+R^2):=by unfold A;positivity
  have HB:0≤B R+R:=by unfold B;positivity
  have H5:‖W z t*(jmul b t:ℂ)‖≤(A R M+(1+R^2))*2*(b+1):=by
    rw [norm_mul]
    exact (mul_le_mul H2 HJ (norm_nonneg _) HA).trans_eq (by ring)
  have H6:‖Wd z t*(jmul b t:ℂ)‖≤(B R+R)*2*(b+1):=by
    rw [norm_mul]
    exact (mul_le_mul H4 HJ (norm_nonneg _) HB).trans_eq (by ring)
  have H7:‖(t:ℂ)/2*(W z t)^2‖≤(A R M+(1+R^2))^2/2:=by
    rw [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    norm_num
    have HH:=pow_le_pow_left₀ (norm_nonneg _) H2 2
    nlinarith only [mul_le_mul (show t/2≤1/2 by linarith) HH (sq_nonneg _) (by norm_num:0≤(1:ℝ)/2)]
  have H8:‖(t:ℂ)*W z t*Wd z t‖≤(A R M+(1+R^2))*(B R+R):=by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_mul ((mul_le_mul ht1.le H2 (norm_nonneg _) zero_le_one).trans_eq (by ring)) H4 (norm_nonneg _) HA
  unfold F Fd NC NDC
  exact ⟨(norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add H1 H5)) H7),(norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add H3 H6)) H8)⟩

theorem F_tail(b r:ℝ)(z:ℂ)(t:ℝ)(hb:0≤b)(hr:0≤r)(hr1:r<1)(hz:|z.re|≤r)(ht:1≤t):
    ‖F b z t‖≤TC b*(1+t)*Real.exp (-(min (1/2) (1-r))*t) ∧
    ‖Fd b z t‖≤TC b*(1+t)*Real.exp (-(min (1/2) (1-r))*t):=by
  let e:=Real.exp (-(min (1/2) (1-r))*t)
  have he:0≤e:=Real.exp_nonneg _
  have he1:e≤1:=Real.exp_le_one_iff.mpr (by
    have H : 0 ≤ min (1/2:ℝ) (1-r) :=le_min (by norm_num) (by linarith)
    nlinarith [mul_nonneg H (show 0≤t by linarith)])
  have hp:0<P:=div_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  have ht0:0<t:=by linarith
  obtain ⟨HV,HD⟩:=tail z r t hr hr1 hz ht
  change ‖W z t‖≤P*e at HV
  change ‖Wd z t‖≤P*e at HD
  have H1:‖Hilbert18BelowComplexLinear.L z t‖≤P*e:=by
    unfold Hilbert18BelowComplexLinear.L cut
    rw [if_neg (not_lt_of_ge ht),Complex.ofReal_zero,mul_zero,sub_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ht0.trans_le (G_lower t ht0))]
    exact (div_le_self (norm_nonneg _) (ht.trans (G_lower t ht0))).trans HV
  have H2:‖Hilbert18BelowComplexLinear.Ld z t‖≤P*e:=by
    unfold Hilbert18BelowComplexLinear.Ld cut
    rw [if_neg (not_lt_of_ge ht),Complex.ofReal_zero,mul_zero,add_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (ht0.trans_le (G_lower t ht0))]
    exact (div_le_self (norm_nonneg _) (ht.trans (G_lower t ht0))).trans HD
  have HJ:‖(jmul b t:ℂ)‖≤2*(b+1):=by rw [Complex.norm_real,Real.norm_eq_abs];exact HilbertStatement.shift_kernel_bound b t hb ht0
  have H3:‖W z t*(jmul b t:ℂ)‖≤P*2*(b+1)*e:=by rw [norm_mul];exact (mul_le_mul HV HJ (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have H4:‖Wd z t*(jmul b t:ℂ)‖≤P*2*(b+1)*e:=by rw [norm_mul];exact (mul_le_mul HD HJ (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have Hsq:e^2≤e:=by nlinarith [mul_nonneg he (sub_nonneg.mpr he1)]
  have H5:‖(t:ℂ)/2*(W z t)^2‖≤t*P^2*e:=by
    rw [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
    norm_num
    have HH:=pow_le_pow_left₀ (norm_nonneg _) HV 2
    nlinarith only [mul_le_mul_of_nonneg_left HH (show 0≤t/2 by positivity),mul_le_mul_of_nonneg_left Hsq (show 0≤t*P^2 by positivity),mul_nonneg (show 0≤t*P^2 by positivity) (sq_nonneg e)]
  have H6:‖(t:ℂ)*W z t*Wd z t‖≤t*P^2*e:=by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
    have HH:=mul_le_mul (mul_le_mul_of_nonneg_left HV ht0.le) HD (norm_nonneg _) (by positivity)
    exact HH.trans (by nlinarith only [mul_le_mul_of_nonneg_left Hsq (show 0≤t*P^2 by positivity)])
  have HE:(P*e+P*2*(b+1)*e)+t*P^2*e≤TC b*(1+t)*e:=by
    unfold TC
    nlinarith only [mul_nonneg (show 0≤P^2 by positivity) he,mul_nonneg (show 0≤t*(P+P*2*(b+1)) by positivity) he]
  unfold F Fd
  exact ⟨((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add H1 H3)) H5)).trans HE,((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add H2 H4)) H6)).trans HE⟩

#print axioms F_deriv
#print axioms F_near
#print axioms F_tail
end Hilbert18BelowComplexF
