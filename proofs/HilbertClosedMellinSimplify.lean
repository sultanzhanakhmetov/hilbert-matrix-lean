import HilbertClosedMellinZetaIdentity
import HilbertHurwitzAtZero
open Complex Set Filter
open scoped Topology
namespace HilbertClosedMellinSimplify
open HilbertClosedMellinZetaIdentity HilbertHurwitzAtZero HilbertZetaPoleCleared
set_option maxHeartbeats 1500000

noncomputable def E2 (z:ℂ):ℂ:=
  (7/2-(2:ℂ)^z+2*(2:ℂ)^(-z))*riemannZeta (z-1)
  +(-1-2*(2:ℂ)^(-z))*riemannZeta z-1/2
  +(2:ℂ)^(-z)*(HZ ((1/4:ℝ):UnitAddCircle) z+3*HZ ((3/4:ℝ):UnitAddCircle) z)

theorem Expr_simplify (z:ℂ) (h2:z≠2):Expr z=E2 z:=by
  have hz1:z-1≠1:=by intro H;apply h2;linear_combination H
  have HQ:=quarter_sum (z-1) hz1
  have Hp:(2:ℂ)^(z-1)=(2:ℂ)^z/2:=by
    rw [sub_eq_add_neg,cpow_add _ _ (by norm_num: (2:ℂ)≠0),cpow_neg_one,div_eq_mul_inv]
  rw [Hp] at HQ
  have Huv:(2:ℂ)^z*(2:ℂ)^(-z)=1:=by
    rw [← cpow_add _ _ (by norm_num:(2:ℂ)≠0),add_neg_cancel,cpow_zero]
  unfold Expr E2 wp hq
  simp_rw [param_one]
  have HE:HZ ((1/4:ℝ):UnitAddCircle) (z-1)=(2:ℂ)^z/2*((2:ℂ)^z/2-1)*riemannZeta (z-1)-HZ ((3/4:ℝ):UnitAddCircle) (z-1):=by rw [← HQ];ring
  rw [HE]
  norm_num only [ofReal_one,ofReal_div,ofReal_ofNat]
  linear_combination (2-(2:ℂ)^z)*riemannZeta (z-1)*Huv

#print axioms Expr_simplify
end HilbertClosedMellinSimplify
