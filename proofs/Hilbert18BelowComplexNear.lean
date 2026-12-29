import Hilbert18BelowComplexKernel
import Hilbert18ContinuationLinearStrip
open Complex Set Filter
namespace Hilbert18BelowComplexNear
open Hilbert18BelowComplexKernel HilbertContinuationKernel Hilbert18ContinuationNearStrip
set_option maxHeartbeats 1700000

noncomputable def A (R M:ℝ):ℝ:=M+2*Real.exp 1*(2+R^3*Real.exp R+R^2*Real.exp 2)+Real.exp 1*R^2/2
noncomputable def B (R:ℝ):ℝ:=Real.exp 1*(2*R*Real.exp 2+R^3*Real.exp R+R)

theorem exp_near (t:ℝ)(ht:0<t)(ht1:t≤1):‖(Real.exp t:ℂ)-1‖≤Real.exp 1*t:=by
  have H:=Complex.norm_exp_sub_sum_le_norm_mul_exp (t:ℂ) 1
  norm_num [← Complex.ofReal_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at H
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have HH:|Real.exp t-1|≤t*Real.exp t:=by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at H
    exact H
  exact (HH.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht1) ht.le)).trans_eq (by ring)

theorem W_near(z:ℂ)(R M t:ℝ)(hR:0≤R)(hw:‖z‖≤R)(ht:0<t)(ht1:t≤1)
    (hM:0≤M)(HM:∀ t∈Icc (0:ℝ) 1,|HilbertBelowKernel.w 1 t-1/8|≤M*t):
    ‖W z t-W0 z‖≤A R M*t:=by
  have H1:=near_V z t R hR hw ht ht1
  have H2:=near_V (0:ℂ) t R hR (by simpa using hR) ht ht1
  have HE:‖(Real.exp t:ℂ)‖≤Real.exp 1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact Real.exp_le_exp.mpr ht1
  have Hbase:‖(HilbertBelowKernel.w 1 t:ℂ)-1/8‖≤M*t:=by
    rw [show (1/8:ℂ)=((1/8:ℝ):ℂ) by norm_num,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact HM t ⟨ht.le,ht1⟩
  have Hdiff:‖(Real.exp t:ℂ)*(V z t-V0 z-(V 0 t-V0 0))‖≤Real.exp 1*(2*(2+R^3*Real.exp R+R^2*Real.exp 2)*t):=by
    rw [norm_mul]
    exact mul_le_mul HE ((norm_sub_le _ _).trans ((add_le_add H1 H2).trans_eq (by ring))) (norm_nonneg _) (by positivity)
  have Hlast:‖((Real.exp t:ℂ)-1)*(-z^2/2)‖≤Real.exp 1*t*(R^2/2):=by
    rw [norm_mul,norm_div,norm_neg,norm_pow]
    norm_num
    exact mul_le_mul (by simpa only [Complex.ofReal_exp] using exp_near t ht ht1) (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by norm_num)) (by positivity) (by positivity)
  have E:W z t-W0 z=((HilbertBelowKernel.w 1 t:ℂ)-1/8)+(Real.exp t:ℂ)*(V z t-V0 z-(V 0 t-V0 0))+((Real.exp t:ℂ)-1)*(-z^2/2):=by unfold W W0 V0;ring
  rw [E]
  refine ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans ((add_le_add (add_le_add Hbase Hdiff) Hlast).trans_eq ?_)
  unfold A
  ring

theorem Wd_near(z:ℂ)(R t:ℝ)(hR:0≤R)(hw:‖z‖≤R)(ht:0<t)(ht1:t≤1):
    ‖Wd z t+z‖≤B R*t:=by
  have H:=near_Vd z t R hR hw ht ht1
  have HE:‖(Real.exp t:ℂ)‖≤Real.exp 1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact Real.exp_le_exp.mpr ht1
  rw [show Wd z t+z=(Real.exp t:ℂ)*(Vd z t+z)-((Real.exp t:ℂ)-1)*z by unfold Wd;ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact ((add_le_add (mul_le_mul HE H (norm_nonneg _) (by positivity)) (mul_le_mul (by simpa only [Complex.ofReal_exp] using exp_near t ht ht1) hw (norm_nonneg _) (by positivity))).trans_eq (by unfold B;ring))

theorem base_lipschitz:∃ M≥0,∀ t∈Icc (0:ℝ) 1,|HilbertBelowKernel.w 1 t-1/8|≤M*t:=by
  obtain ⟨M,hM,HM⟩:=HilbertBelowAbelLimit.w_lipschitz 1
  rw [show HilbertBelowKernel.w0 1=1/8 by unfold HilbertBelowKernel.w0;ring] at HM
  exact ⟨M,hM,HM⟩

#print axioms exp_near
#print axioms W_near
#print axioms Wd_near
#print axioms base_lipschitz
end Hilbert18BelowComplexNear
