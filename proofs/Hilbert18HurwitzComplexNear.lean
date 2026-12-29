import Hilbert18HurwitzComplexKernel
open Complex Set Filter MeasureTheory
namespace Hilbert18HurwitzComplexNear
open Hilbert18HurwitzComplexKernel
set_option maxHeartbeats 1000000

theorem exp_sub_one_bound (w:ℂ):‖Complex.exp w-1‖≤‖w‖*Real.exp ‖w‖:=by
  have H:=Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
  simpa using H

theorem local_rems (q:ℂ)(R t:ℝ)(hR:0≤R)(hq:‖q‖≤R)(ht:0<t)(ht1:t≤1):
    ‖E1 (-q*t)‖≤R^2*Real.exp R*t^2 ∧
    ‖E2 (-q*t)‖≤R^3*Real.exp R*t^3 ∧
    ‖Complex.exp (-q*t)-1‖≤R*Real.exp R*t:=by
  have H:‖-q*(t:ℂ)‖≤R*t:=by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right hq ht.le
  have H2:‖-q*(t:ℂ)‖≤R:=H.trans (mul_le_of_le_one_right hR ht1)
  have He:=Real.exp_le_exp.mpr H2
  refine ⟨?_,?_,?_⟩
  · exact ((E1_bound _).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) H 2) He (Real.exp_nonneg _) (by positivity))).trans_eq (by ring)
  · exact ((E2_bound _).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) H 3) He (Real.exp_nonneg _) (by positivity))).trans_eq (by ring)
  · exact ((exp_sub_one_bound _).trans (mul_le_mul H He (Real.exp_nonneg _) (by positivity))).trans_eq (by ring)

theorem u1_bound(q:ℂ)(R:ℝ)(hR:0≤R)(hq:‖q‖≤R):‖u1 q‖≤(R^2+R)/2:=by
  unfold u1
  rw [norm_div,norm_ofNat]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by rw [norm_pow];linarith [pow_le_pow_left₀ (norm_nonneg q) hq 2])) (by norm_num)

theorem numerator_norm(q:ℂ)(R t:ℝ)(hR:0≤R)(hq:‖q‖≤R)(ht:0<t)(ht1:t<1):
    ‖R1 q t*(den t:ℂ)‖≤(R^2*Real.exp R+R*Real.exp 1)*t^2 ∧
    ‖R2 q t*(den t:ℂ)‖≤(R^3*Real.exp R+R*Real.exp 1+(R^2+R)/2*Real.exp 1)*t^3 ∧
    ‖R1D q t*(den t:ℂ)‖≤(R*Real.exp R+Real.exp 1)*t^2 ∧
    ‖R2D q t*(den t:ℂ)‖≤(R^2*Real.exp R+Real.exp 1+(R+1/2)*Real.exp 1)*t^3:=by
  obtain ⟨H1,H2,H3⟩:=local_rems q R t hR hq ht ht1.le
  obtain ⟨K1,K2,K3⟩:=local_rems 1 1 t (by norm_num) (by norm_num) ht ht1.le
  simp only [neg_one_mul,one_pow,one_mul] at K1 K2 K3
  have HU:=u1_bound q R hR hq
  have Hhalf:‖q-1/2‖≤R+1/2:=by
    have H:=norm_sub_le q (1/2:ℂ)
    rw [norm_div,norm_one,norm_ofNat] at H
    linarith
  have Ht:‖(t:ℂ)‖=t:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  refine ⟨?_,?_,?_,?_⟩
  · rw [R1_num _ _ ht ht1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have Hm:=mul_le_mul hq K1 (norm_nonneg _) hR
    linarith only [H1,Hm,show R^2*Real.exp R*t^2+R*(Real.exp 1*t^2)=(R^2*Real.exp R+R*Real.exp 1)*t^2 by ring]
  · rw [R2_num _ _ ht ht1]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (le_refl _)).trans ?_)
    rw [norm_mul,norm_mul,norm_mul,Ht]
    have Ha:=mul_le_mul hq K2 (norm_nonneg _) hR
    have Hb:=mul_le_mul (mul_le_mul_of_nonneg_right HU ht.le) K1 (norm_nonneg _) (by positivity)
    linarith only [H2,Ha,Hb,show R^3*Real.exp R*t^3+R*(Real.exp 1*t^3)+((R^2+R)/2*t)*(Real.exp 1*t^2)=(R^3*Real.exp R+R*Real.exp 1+(R^2+R)/2*Real.exp 1)*t^3 by ring]
  · rw [R1D_num _ _ ht ht1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_neg,Ht]
    have Hm:=mul_le_mul_of_nonneg_left H3 ht.le
    linarith only [Hm,K1,show t*(R*Real.exp R*t)+Real.exp 1*t^2=(R*Real.exp R+Real.exp 1)*t^2 by ring]
  · rw [R2D_num _ _ ht ht1]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (le_refl _)).trans ?_)
    rw [norm_mul,norm_neg,Ht,norm_mul,norm_mul,Ht]
    have Ha:=mul_le_mul_of_nonneg_left H1 ht.le
    have Hb:=mul_le_mul (mul_le_mul_of_nonneg_right Hhalf ht.le) K1 (norm_nonneg _) (by positivity)
    linarith only [Ha,K2,Hb,show t*(R^2*Real.exp R*t^2)+Real.exp 1*t^3+((R+1/2)*t)*(Real.exp 1*t^2)=(R^2*Real.exp R+Real.exp 1+(R+1/2)*Real.exp 1)*t^3 by ring]

theorem divide_near (g:ℂ)(t C:ℝ)(m:ℕ)(ht:0<t)(ht1:t<1)(hC:0≤C)
    (H:‖g*(den t:ℂ)‖≤C*t^(m+1)):‖g/(t:ℂ)^m‖≤C*Real.exp 1:=by
  have hd:=den_pos t ht
  have Hlower:=den_lower t ht ht1.le
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,pow_succ] at H
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  apply (div_le_iff₀ (pow_pos ht _)).mpr
  have Hmul:=mul_le_mul_of_nonneg_left Hlower (norm_nonneg g)
  have H1:‖g‖*(t*Real.exp (-1))≤C*t^m*t:=Hmul.trans (by simpa only [← mul_assoc] using H)
  have H2:‖g‖*Real.exp (-1)≤C*t^m:= (mul_le_mul_iff_right₀ ht).mp (by nlinarith only [H1])
  have H3:=mul_le_mul_of_nonneg_right H2 (Real.exp_nonneg 1)
  rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at H3
  exact H3.trans_eq (by ring)

#print axioms exp_sub_one_bound
#print axioms local_rems
#print axioms u1_bound
#print axioms numerator_norm
#print axioms divide_near
end Hilbert18HurwitzComplexNear
