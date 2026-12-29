import ReferenceSymbolSmooth
import ProjectedHilbertFactor
import PositiveDeterminantAsymptotic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace HilbertBelowSymbol
open ReferenceSymbolAnalytic ReferenceFlatTail ReferenceSymbolSmooth GreenSmoothSymbol GreenSmoothFunctional GreenSpectralExp InfiniteGreenSpectral DualHahnHilbertBasis DualHahnOrthogonality PositiveDeterminantAsymptotic LogEmbeddingHilbert LogEmbeddingFiniteDerivative FiniteExpDerivative
set_option maxHeartbeats 1500000

noncomputable def g (β x:ℝ):ℝ:=1-β/(Real.cosh (Real.pi*x))
noncomputable def f (β x:ℝ):ℝ:=Real.log (g β x)
noncomputable def U (β u:ℝ):ℝ:=if u≤0 then 0 else Real.log (1-β/C (yOf u))
noncomputable def tail (β u:ℝ):ℝ:=Real.log (1-β*(2*E u/(1+E u^2)))

theorem g_pos (β x:ℝ) (hβ:β<1):0<g β x:=by
  have H:=Real.one_le_cosh (Real.pi*x)
  unfold g
  rw [sub_pos,div_lt_one (Real.cosh_pos _)]
  linarith

theorem U_zero (β:ℝ):U β 0=0:=by simp [U]
theorem U_res (β x:ℝ):U β (res x)=f β x:=by
  have hp:=res_pos x
  have Hy:yOf (res x)=x^2:=by unfold yOf res;rw [inv_inv];ring
  unfold U f g
  rw [if_neg (not_le_of_gt hp),Hy,C_eq _ (sq_nonneg x),Real.sqrt_sq_eq_abs]
  congr 2
  rw [← abs_of_pos Real.pi_pos,← abs_mul,Real.cosh_abs,abs_of_pos Real.pi_pos]

theorem tail_zero (β:ℝ):tail β 0=0:=by simp [tail,E_zero]

theorem tail_smoothAt (β:ℝ):ContDiffAt ℝ 3 (tail β) 0:=by
  have HE : ContDiffAt ℝ 3 E 0 := E_smooth.contDiffAt (Iio_mem_nhds (by norm_num))
  have H1 : ContDiffAt ℝ 3 (fun u => 2*E u/(1+E u^2)) 0 :=
    (contDiffAt_const.mul HE).div (contDiffAt_const.add (HE.pow 2)) (by simp [E_zero])
  have H2 : ContDiffAt ℝ 3 (fun u => 1-β*(2*E u/(1+E u^2))) 0 :=
    contDiffAt_const.sub (contDiffAt_const.mul H1)
  exact H2.log (by simp [E_zero])

theorem U_tail (β u:ℝ) (hu:0<u) (hu1:u<1):U β u=tail β u:=by
  unfold U tail
  rw [if_neg (not_le_of_gt hu),C_eq _ (yOf_nonneg u hu (by linarith)),sech_exp u hu]
  unfold z
  congr 1
  all_goals ring

theorem U_smooth (β:ℝ) (hβ:β<1):ContDiffOn ℝ 3 (U β) (Icc 0 4):=by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with h|h
  · subst u
    apply (tail_smoothAt β).contDiffWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with z hz hz1
      rcases eq_or_lt_of_le hz.1 with h|h
      · rw [← h,U_zero,tail_zero]
      · exact U_tail β z h hz1
    · rw [U_zero,tail_zero]
  · have hy:=yOf_nonneg u h hu.2
    have HC : ContDiffAt ℝ 3 (fun u=>C (yOf u)) u:=
      ((C_analytic (yOf u)).contDiffAt).comp u (by unfold yOf;fun_prop (disch:=exact h.ne'))
    have HD : ContDiffAt ℝ 3 (fun u=>1-β/C (yOf u)) u := contDiffAt_const.sub (contDiffAt_const.div HC (C_pos _ hy).ne' : ContDiffAt ℝ 3 (fun u=>β/C (yOf u)) u)
    have Hpos :0<1-β/C (yOf u):=by rw [C_eq _ hy];exact g_pos β (Real.sqrt (yOf u)) hβ
    have Hlog:=HD.log Hpos.ne'
    apply Hlog.contDiffWithinAt.congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with x hx
      simp [U,not_le_of_gt (show 0<x from hx)]
    · simp [U,not_le_of_gt h]

theorem det_zero (n:ℕ) (α:ℝ):HilbertStatement.detHilbert n α 0=1:=by simp [HilbertStatement.detHilbert]

#print axioms g_pos
#print axioms U_res
#print axioms U_smooth
#print axioms det_zero
end HilbertBelowSymbol
