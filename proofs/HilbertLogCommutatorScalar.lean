import CenteredGreenTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Filter Set Finset MeasureTheory
open scoped Topology
namespace HilbertLogCommutatorScalar
open CenteredGreenTail LogEmbeddingScalar
set_option maxHeartbeats 1000000

theorem log_quarter_bound (t : ℝ) (ht : 0<t) :
    Real.log t≤4*t^(1/4:ℝ) := by
  have H := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (1/4:ℝ))
  rw [Real.log_rpow ht] at H
  linarith

theorem log_ratio_bound (x y : ℝ) (hx : 0<x) (hy : 0<y) (hxy : x≤y) :
    |Real.log x-Real.log y|≤4*(y/x)^(1/4:ℝ) := by
  have H : Real.log x≤Real.log y := Real.log_le_log hx hxy
  rw [abs_of_nonpos (sub_nonpos.mpr H),neg_sub,← Real.log_div hy.ne' hx.ne']
  exact log_quarter_bound _ (div_pos hy hx)

theorem normalized_envelope_left (x y : ℝ) (hx : 0<x) (hy : 0<y) (h : y≤x) :
    |Real.log x-Real.log y| *(1/x)*(Real.sqrt x/Real.sqrt y)≤
      4*x^(-1/4:ℝ)*y^(-3/4:ℝ) := by
  have H := log_ratio_bound y x hy hx h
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
    _ = 4*(x^(1/4:ℝ)*x^(-1:ℝ)*x^(1/2:ℝ))*(y^(-1/4:ℝ)*y^(-1/2:ℝ)) := by ring
    _ = _ := by rw [E1,E2]

theorem normalized_envelope_right (x y : ℝ) (hx : 0<x) (hy : 0<y) (h : x≤y) :
    |Real.log x-Real.log y| *(1/y)*(Real.sqrt x/Real.sqrt y)≤
      4*x^(1/4:ℝ)*y^(-5/4:ℝ) := by
  have H := log_ratio_bound x y hx hy h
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
    _ = 4*(x^(-1/4:ℝ)*x^(1/2:ℝ))*(y^(1/4:ℝ)*y^(-1:ℝ)*y^(-1/2:ℝ)) := by ring
    _ = _ := by rw [E1,E2]

theorem G_global_center_bound (α : ℝ) (ha : 1/2≤α) :
    ∃ C : ℝ, 0<C ∧ ∀ j : ℕ, G α j≤C/X α j := by
  let C := 1+α/2+(α/2)*G α 0
  have hg := G_nonneg α ha 0
  have hp : 0<α/2 := by linarith
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro j
  by_cases hj : j=0
  · subst j
    simp only [X,Nat.cast_zero,zero_add]
    apply (le_div_iff₀ hp).2
    dsimp [C]
    nlinarith
  · have hj' : 0<j := Nat.pos_of_ne_zero hj
    have H := G_upper α ha j hj'
    apply H.trans
    have hjR : 0<(j:ℝ) := Nat.cast_pos.mpr hj'
    have hj1 : (1:ℝ)≤j := by exact_mod_cast hj'
    have hx : 0<X α j := by unfold X;positivity
    apply (div_le_div_iff₀ hjR hx).2
    unfold X
    dsimp [C]
    nlinarith [mul_nonneg hg (show 0≤(α/2)*(j:ℝ) by positivity),
      mul_nonneg hp.le (sub_nonneg.mpr hj1)]

#print axioms log_quarter_bound
#print axioms log_ratio_bound
#print axioms normalized_envelope_left
#print axioms normalized_envelope_right
#print axioms G_global_center_bound
end HilbertLogCommutatorScalar
