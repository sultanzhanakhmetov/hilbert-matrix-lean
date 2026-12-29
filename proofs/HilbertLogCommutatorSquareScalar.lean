import HilbertLogCommutatorScalar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Filter Set Finset MeasureTheory
open scoped Topology
namespace HilbertLogCommutatorSquareScalar
open CenteredGreenTail LogEmbeddingScalar
set_option maxHeartbeats 1000000

theorem log_eighth_bound (t : ℝ) (ht : 0<t) :
    Real.log t≤8*t^(1/8:ℝ) := by
  have H := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (1/8:ℝ))
  rw [Real.log_rpow ht] at H
  linarith

theorem log_ratio_square_bound (x y : ℝ) (hx : 0<x) (hy : 0<y) (hxy : x≤y) :
    |Real.log x-Real.log y|^2≤64*(y/x)^(1/4:ℝ) := by
  have H : Real.log x≤Real.log y := Real.log_le_log hx hxy
  rw [abs_of_nonpos (sub_nonpos.mpr H),neg_sub,← Real.log_div hy.ne' hx.ne']
  have hp:0<y/x:=div_pos hy hx
  have Hlog:0≤Real.log (y/x):=Real.log_nonneg (by rwa [le_div_iff₀ hx,one_mul])
  have HS:=pow_le_pow_left₀ Hlog (log_eighth_bound _ hp) 2
  calc
    _ ≤ (8*(y/x)^(1/8:ℝ))^2:=HS
    _ = _:=by rw [mul_pow,← Real.rpow_mul_natCast hp.le];norm_num

theorem normalized_square_left (x y : ℝ) (hx : 0<x) (hy : 0<y) (h : y≤x) :
    |Real.log x-Real.log y|^2 *(1/x)*(Real.sqrt x/Real.sqrt y)≤
      64*x^(-1/4:ℝ)*y^(-3/4:ℝ) := by
  have H := log_ratio_square_bound y x hy hx h
  rw [abs_sub_comm] at H
  have HH := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H (by positivity : 0≤1/x))
    (by positivity : 0≤Real.sqrt x/Real.sqrt y)
  refine HH.trans_eq ?_
  rw [Real.div_rpow hx.le hy.le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  rw [div_eq_mul_inv (x^(1/2:ℝ)) (y^(1/2:ℝ)),← Real.rpow_neg hy.le (1/2),one_div x,← Real.rpow_neg_one x,
    div_eq_mul_inv (x^(1/4:ℝ)) (y^(1/4:ℝ)),← Real.rpow_neg hy.le (1/4)]
  have E1 : x^(1/4:ℝ)*x^(-1:ℝ)*x^(1/2:ℝ)=x^(-1/4:ℝ) := by
    rw [← Real.rpow_add hx,← Real.rpow_add hx];norm_num
  have E2 : y^(-1/4:ℝ)*y^(-1/2:ℝ)=y^(-3/4:ℝ) := by rw [← Real.rpow_add hy];norm_num
  calc
    _ = 64*(x^(1/4:ℝ)*x^(-1:ℝ)*x^(1/2:ℝ))*(y^(-1/4:ℝ)*y^(-1/2:ℝ)) := by ring
    _ = _ := by rw [E1,E2]

theorem normalized_square_right (x y : ℝ) (hx : 0<x) (hy : 0<y) (h : x≤y) :
    |Real.log x-Real.log y|^2 *(1/y)*(Real.sqrt x/Real.sqrt y)≤
      64*x^(1/4:ℝ)*y^(-5/4:ℝ) := by
  have H := log_ratio_square_bound x y hx hy h
  have HH := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H (by positivity : 0≤1/y))
    (by positivity : 0≤Real.sqrt x/Real.sqrt y)
  refine HH.trans_eq ?_
  rw [Real.div_rpow hy.le hx.le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  rw [div_eq_mul_inv (x^(1/2:ℝ)) (y^(1/2:ℝ)),← Real.rpow_neg hy.le (1/2),one_div y,← Real.rpow_neg_one y,
    div_eq_mul_inv (y^(1/4:ℝ)) (x^(1/4:ℝ)),← Real.rpow_neg hx.le (1/4)]
  have E1 : x^(-1/4:ℝ)*x^(1/2:ℝ)=x^(1/4:ℝ) := by rw [← Real.rpow_add hx];norm_num
  have E2 : y^(1/4:ℝ)*y^(-1:ℝ)*y^(-1/2:ℝ)=y^(-5/4:ℝ) := by
    rw [← Real.rpow_add hy,← Real.rpow_add hy];norm_num
  calc
    _ = 64*(x^(-1/4:ℝ)*x^(1/2:ℝ))*(y^(1/4:ℝ)*y^(-1:ℝ)*y^(-1/2:ℝ)) := by ring
    _ = _ := by rw [E1,E2]


#print axioms log_eighth_bound
#print axioms log_ratio_square_bound
#print axioms normalized_square_left
#print axioms normalized_square_right
end HilbertLogCommutatorSquareScalar
