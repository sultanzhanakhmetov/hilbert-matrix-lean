import Hilbert18AmplitudeQuadraticKernel
import Hilbert18AmplitudeRegKernel
import HilbertCriticalConstants
import HilbertBelowConstantSplit
open Set Filter MeasureTheory
namespace Hilbert18AmplitudeIntegralBounds
open HilbertStatement Hilbert18AmplitudeQuadraticKernel Hilbert18AmplitudeRegKernel
set_option maxHeartbeats 900000

theorem diff_tail (a t:ℝ)(ht:1≤t):
    |v a t-v 0 t|≤2*a^2*Real.exp (-t):=by
  have hp:0<t:=by linarith
  obtain ⟨H0,H1⟩:=v_difference_bound a t hp
  rw [abs_of_nonneg H0]
  refine H1.trans ?_
  have hd:0<Real.exp (2*t)-1:=sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hE:2≤Real.exp (2*t):=by linarith [Real.add_one_le_exp (2*t)]
  have hE2:Real.exp (2*t)/2≤Real.exp (2*t)-1:=by linarith
  calc
    _ ≤ a^2*t/(Real.exp (2*t)/2):=div_le_div_of_nonneg_left (by positivity) (by positivity) hE2
    _ = 2*a^2*(t*Real.exp (-(2*t))):=by rw [Real.exp_neg];ring
    _ ≤ 2*a^2*Real.exp (-t):=by
      have Ht:t≤Real.exp t:=by linarith [Real.add_one_le_exp t]
      have H':t*Real.exp (-(2*t))≤Real.exp (-t):=by
        calc
          _ ≤ Real.exp t*Real.exp (-(2*t)):=mul_le_mul_of_nonneg_right Ht (Real.exp_nonneg _)
          _ = _:=by rw [← Real.exp_add];congr 1;ring
      exact mul_le_mul_of_nonneg_left H' (by positivity)

theorem diff_reg_tail (a t:ℝ)(ht:1≤t):
    |(v a t-v 0 t)/(2*Real.sinh (t/2))|≤2*a^2*Real.exp (-t):=by
  have hp:0<t:=by linarith
  have hs:1≤2*Real.sinh (t/2):=by linarith [Real.self_le_sinh_iff.mpr (show 0≤t/2 by linarith)]
  rw [abs_div,abs_of_pos (by linarith:0<2*Real.sinh (t/2))]
  exact (div_le_self (abs_nonneg _) hs).trans (diff_tail a t ht)

theorem diff_bound_all (a t:ℝ)(ht:0<t):
    |v a t-v 0 t|≤2*Real.exp 1*a^2*Real.exp (-t):=by
  by_cases h:1≤t
  · refine (diff_tail a t h).trans ?_
    have HE:1≤Real.exp 1:=Real.one_le_exp_iff.mpr (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right HE (show 0≤2*a^2*Real.exp (-t) by positivity)]
  · refine (v_difference_uniform a t ht).trans ?_
    have HE:1≤Real.exp 1*Real.exp (-t):=by rw [← Real.exp_add];apply Real.one_le_exp_iff.mpr;linarith
    nlinarith [mul_le_mul_of_nonneg_right HE (sq_nonneg a)]

noncomputable def dr (a t:ℝ):ℝ:=(v a t-v 0 t)/(2*Real.sinh (t/2))-(if t<1 then a^2/(2*t) else 0)

theorem reg_integral_quad:
    ∃ C≥0,∀ a∈Icc (0:ℝ) 1,|(∫ t in Ioi (0:ℝ),dr a t)|≤C*a^2:=by
  obtain ⟨B,hB,HB⟩:=reg_near_bound
  refine ⟨B+2,by positivity,?_⟩
  intro a ha
  let bound:=fun t:ℝ=>if t<1 then B*a^2 else 2*a^2*Real.exp (-t)
  have Hc:IntegrableOn bound (Ioi 0):=by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
    constructor
    · have H0:IntegrableOn (fun _:ℝ=>B*a^2) (Ioc (0:ℝ) 1):=integrableOn_const (by simp)
      apply H0.congr
      have Hne:∀ᵐ t∂volume.restrict (Ioc (0:ℝ) 1),t≠1:=by rw [ae_iff];simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc,Hne] with t ht hne
      simp [bound,lt_of_le_of_ne ht.2 hne]
    · apply ((integrableOn_exp_neg_Ioi 1).const_mul (2*a^2)).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp [bound,not_lt_of_ge (le_of_lt (show 1<t from ht))]
  have Hle:∀ᵐ t∂volume.restrict (Ioi (0:ℝ)),‖dr a t‖≤bound t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0<t at ht
    rw [Real.norm_eq_abs,dr]
    by_cases h:t<1
    · rw [if_pos h,show bound t=B*a^2 by simp [bound,h]]
      exact HB a ha t ⟨ht,h⟩
    · rw [if_neg h,sub_zero,show bound t=2*a^2*Real.exp (-t) by simp [bound,h]]
      exact diff_reg_tail a t (le_of_not_gt h)
  apply (norm_integral_le_of_norm_le Hc Hle).trans
  have Ebound:(∫ t in Ioi (0:ℝ),bound t) = B*a^2+2*a^2*Real.exp (-1):=by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),setIntegral_union (by exact Set.disjoint_left.mpr (by intro x hx hy; exact not_lt_of_ge hx.2 hy)) measurableSet_Ioi]
    · have E1:∫ t in Ioc (0:ℝ) 1,bound t=B*a^2:=by
        have Hne:∀ᵐ t∂volume.restrict (Ioc (0:ℝ) 1),t≠1:=by rw [ae_iff];simp
        have EE:∀ᵐ t∂volume.restrict (Ioc (0:ℝ) 1),bound t=B*a^2:=by
          filter_upwards [ae_restrict_mem measurableSet_Ioc,Hne] with t ht hne
          simp [bound,lt_of_le_of_ne ht.2 hne]
        rw [integral_congr_ae EE,integral_const]
        simp
      have E2:∫ t in Ioi (1:ℝ),bound t=2*a^2*Real.exp (-1):=by
        have EE:∀ᵐ t∂volume.restrict (Ioi (1:ℝ)),bound t=2*a^2*Real.exp (-t):=by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          simp [bound,not_lt_of_ge (le_of_lt (show 1<t from ht))]
        rw [integral_congr_ae EE,integral_const_mul,integral_exp_neg_Ioi]
      rw [E1,E2]
    · exact Hc.mono_set (fun t ht=>ht.1)
    · exact Hc.mono_set (Ioi_subset_Ioi (by norm_num))
  rw [Ebound]
  nlinarith [mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by norm_num :(-1:ℝ)≤0)) (show 0≤2*a^2 by positivity)]

#print axioms diff_tail
#print axioms diff_reg_tail
#print axioms diff_bound_all
#print axioms reg_integral_quad
end Hilbert18AmplitudeIntegralBounds
