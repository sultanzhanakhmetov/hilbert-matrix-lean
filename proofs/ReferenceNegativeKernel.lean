import ReferenceComplexJoint
import CircleDiagonalSigned

open MeasureTheory Set Filter Complex
open scoped Topology
namespace ReferenceNegativeKernel
open ReferenceMomentRecurrence ReferenceCoefficientRecurrence ReferenceComplexJoint DoubleSeriesComplex CircleDiagonal CircleDiagonalSigned
set_option maxHeartbeats 1000000

noncomputable def a0 (t q : ℝ) := Real.cosh (t/2)*(1+q^2)
noncomputable def b0 (t q : ℝ) := Real.sinh (t/2)*q
noncomputable def D0 (t q : ℝ) := Real.sqrt ((a0 t q)^2-4*(b0 t q)^2)
noncomputable def L0 (t q : ℝ) := (a0 t q+D0 t q)/2
noncomputable def d0 (t q : ℝ) : ℂ := ((b0 t q/L0 t q:ℝ):ℂ)*I

theorem discriminant (t q : ℝ) :
    (a0 t q)^2-4*(b0 t q)^2=(1+q^2)^2+(1-q^2)^2*Real.sinh (t/2)^2 := by
  unfold a0 b0
  linear_combination ((1+q^2)^2)*Real.cosh_sq_sub_sinh_sq (t/2)

theorem discriminant_pos (t q : ℝ) : 0<(a0 t q)^2-4*(b0 t q)^2 := by rw [discriminant]; positivity

theorem a_pos (t q : ℝ) : 0<a0 t q := by unfold a0; positivity

theorem D_square (t q : ℝ) : (D0 t q)^2=(a0 t q)^2-4*(b0 t q)^2 :=
  Real.sq_sqrt (discriminant_pos t q).le

theorem D_nonneg (t q : ℝ) : 0≤D0 t q := Real.sqrt_nonneg _

theorem a_gt (t q : ℝ) : 2*|b0 t q|<a0 t q := by
  have H := discriminant_pos t q
  have HA := a_pos t q
  have HB := abs_nonneg (b0 t q)
  nlinarith [sq_abs (b0 t q)]

theorem L_gt_abs (t q : ℝ) : |b0 t q|<L0 t q := by
  unfold L0
  linarith [a_gt t q,D_nonneg t q]

theorem L_pos (t q : ℝ) : 0<L0 t q := (abs_nonneg _).trans_lt (L_gt_abs t q)

theorem d_norm (t q : ℝ) : ‖d0 t q‖<1 := by
  unfold d0
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_I,mul_one,abs_div,abs_of_pos (L_pos t q),div_lt_one (L_pos t q)]
  exact L_gt_abs t q

theorem L_quadratic (t q : ℝ) : (L0 t q)^2+(b0 t q)^2=a0 t q*L0 t q := by
  unfold L0
  nlinarith only [D_square t q]

theorem L_linear (t q : ℝ) :
    (L0 t q:ℂ)*d0 t q=(b0 t q:ℂ)*I := by
  unfold d0
  push_cast
  field_simp [show (L0 t q:ℂ)≠0 from ofReal_ne_zero.mpr (L_pos t q).ne']
  <;> ring

theorem factor_constant (t q : ℝ) :
    (L0 t q:ℂ)*(1-(d0 t q)^2)=(a0 t q:ℂ) := by
  unfold d0
  rw [mul_pow,I_sq]
  push_cast
  field_simp [show (L0 t q:ℂ)≠0 from ofReal_ne_zero.mpr (L_pos t q).ne']
  have HR := congrArg (fun x : ℝ => (x:ℂ)) (L_quadratic t q)
  push_cast at HR
  linear_combination HR

theorem factor_D (t q : ℝ) :
    (L0 t q:ℂ)*(1+(d0 t q)^2)=(D0 t q:ℂ) := by
  have H := factor_constant t q
  have E : (2:ℂ)*(L0 t q:ℂ)-(a0 t q:ℂ)=(D0 t q:ℂ) := by unfold L0; push_cast; ring
  linear_combination E-H

theorem denom_factor (t q x : ℝ) :
    jointDen t q (e x) (-e (-x))=(L0 t q:ℂ)*(1-d0 t q*e x)*(1+d0 t q*e (-x)) := by
  have H := e_mul_neg x
  have H1 := L_linear t q
  have H2 := factor_constant t q
  have E : jointDen t q (e x) (-e (-x)) =
      (a0 t q:ℂ)-(b0 t q:ℂ)*I*(e x-e (-x)) := by
    unfold jointDen C J a0 b0
    simp only [ofReal_mul,ofReal_sub,ofReal_add,ofReal_pow,ofReal_one]
    linear_combination (Real.cosh (t/2):ℂ)*(q:ℂ)^2*H
  rw [E]
  linear_combination (L0 t q:ℂ)*(d0 t q)^2*H-H2+(e x-e (-x))*H1

theorem diagonal_q (t q : ℝ) (hq : |q|<1) :
    (∑' n : ℕ, moment t n n*((-(q*q):ℝ):ℂ)^n)=(D0 t q:ℂ)⁻¹ := by
  have H := mean_eval_neg (B t q) (B_norm t q hq)
  have E (x : ℝ) : EvalC (B t q) (e x) (-e (-x))=
      (L0 t q:ℂ)⁻¹*((1-d0 t q*e x)⁻¹*(1-(-d0 t q)*e (-x))⁻¹) := by
    rw [joint_eval t q hq _ _ (by rw [e_norm]) (by rw [norm_neg,e_norm]),denom_factor t q x,mul_inv_rev,mul_inv_rev]
    rw [show 1-(-d0 t q)*e (-x)=1+d0 t q*e (-x) by ring]
    ring
  simp_rw [E] at H
  have Hmean := geometric_mean2 (d0 t q) (-d0 t q) (d_norm t q) (by rw [norm_neg]; exact d_norm t q)
  unfold mean at H Hmean
  rw [integral_const_mul] at H
  have HH : (∑' n : ℕ, B t q (n,n)*(-1:ℂ)^n)=(L0 t q:ℂ)⁻¹*(1+(d0 t q)^2)⁻¹ := by
    rw [← H,← show 1-d0 t q*(-d0 t q)=1+(d0 t q)^2 by ring,← Hmean]
    ring
  have EB (n : ℕ) : B t q (n,n)*(-1:ℂ)^n=moment t n n*((-(q*q):ℝ):ℂ)^n := by
    unfold B
    push_cast
    rw [show -((q:ℂ)*(q:ℂ))=(-1:ℂ)*((q:ℂ)*(q:ℂ)) by ring,mul_pow,mul_pow]
    ring
  simp_rw [EB] at HH
  rw [HH,← mul_inv_rev,mul_comm (1+(d0 t q)^2),factor_D t q]

theorem diagonal_kernel_negative (t r : ℝ) (hr0 : 0≤r) (hr : r<1) :
    (∑' n : ℕ, moment t n n*((-r:ℝ):ℂ)^n)=
      ((Real.sqrt ((1+r)^2+(1-r)^2*Real.sinh (t/2)^2)):ℂ)⁻¹ := by
  let q := Real.sqrt r
  have Hq0 : 0≤q := Real.sqrt_nonneg _
  have Hq : q*q=r := Real.mul_self_sqrt hr0
  have Hqlt : |q|<1 := by rw [abs_of_nonneg Hq0]; nlinarith
  have H := diagonal_q t q Hqlt
  rw [Hq] at H
  rw [H]
  congr 2
  unfold D0
  rw [discriminant,pow_two q,Hq]

#print axioms denom_factor
#print axioms diagonal_q
#print axioms diagonal_kernel_negative
end ReferenceNegativeKernel
