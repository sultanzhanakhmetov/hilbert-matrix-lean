import HilbertBelowGammaIntegralIdentity
import HilbertBelowCounterterm
import Mathlib.Analysis.MellinTransform
open Filter Set MeasureTheory Asymptotics
open scoped Topology
namespace HilbertHurwitzKernel
open HilbertBelowGammaDominated HilbertBelowLogGammaKernel HilbertBelowCounterterm
set_option maxHeartbeats 1600000

noncomputable def F (q t:ℝ):ℝ:=(Real.exp (-q*t)-Real.exp (-t))/(1-Real.exp (-t))
noncomputable def R (q t:ℝ):ℝ:=F q t-(if t<1 then 1-q else 0)

theorem reg_identity (q t:ℝ) (ht:0<t):
    R q t/t= -(fu q t/(1-Real.exp (-t)))+(1-q)*(k t-(if t<1 then 1/t else 0)):=by
  have hden:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold R F fu TraceGammaIntegral.frullani k
  rw [neg_one_mul]
  split_ifs <;> field_simp [ht.ne',hden.ne'] <;> ring

theorem ctr_integrable:IntegrableOn (fun t:ℝ=>k t-(if t<1 then 1/t else 0)) (Ioi 0):=by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
  constructor
  · apply near_integrable.congr
    have Hne:∀ᵐ t∂volume.restrict (Ioc (0:ℝ) 1),t≠1:=by
      rw [ae_iff];simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc,Hne] with t ht hne
    rw [if_pos (lt_of_le_of_ne ht.2 hne)]
  · apply tail_integrable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [if_neg (not_lt_of_ge (le_of_lt ht)),sub_zero]

theorem reg_integral (q:ℝ) (hq:0<q):
    (∫ t in Ioi (0:ℝ),R q t/t)=Real.log (Real.Gamma q)+(q-1)*Real.eulerMascheroniConstant:=by
  rw [integral_congr_ae (show (fun t=>R q t/t)=ᵐ[volume.restrict (Ioi 0)]fun t=> -(fu q t/(1-Real.exp (-t)))+(1-q)*(k t-(if t<1 then 1/t else 0)) by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact reg_identity q t ht)]
  have H1:IntegrableOn (fun t=> -(fu q t/(1-Real.exp (-t)))) (Ioi 0):=(fu_over_integrable q hq).neg
  have H2:IntegrableOn (fun t=> (1-q)*(k t-(if t<1 then 1/t else 0))) (Ioi 0):=ctr_integrable.const_mul _
  rw [integral_add H1 H2,integral_neg,integral_const_mul,HilbertBelowGammaIntegralIdentity.gamma_kernel_integral q hq,counterterm_zero]
  ring

theorem near (q:ℝ):∃ C≥0,∀ t∈Ioo (0:ℝ) 1, |R q t|≤C*t:=by
  obtain ⟨M,hM,HM⟩:=G_lipschitz q
  refine ⟨(M+|1-q|)*Real.exp 1,by positivity,?_⟩
  intro t ht
  have hden:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [ht.1]))
  have Hden : t*Real.exp (-1)≤1-Real.exp (-t):=by
    have H:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_nonneg (-t))
    rw [add_mul,one_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero] at H
    have H2:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -1≤-t by linarith [ht.2])) ht.1.le
    linarith
  have Hfu:|fu q t/(1-Real.exp (-t))|≤M*Real.exp 1:=by
    rw [abs_div,abs_of_pos hden,← G_eq q t ht.1]
    refine (div_le_div_of_nonneg_right (HM t ⟨ht.1.le,ht.2.le⟩) hden.le).trans ?_
    refine (div_le_div_of_nonneg_left (mul_nonneg hM ht.1.le) (mul_pos ht.1 (Real.exp_pos _)) Hden).trans_eq ?_
    rw [Real.exp_neg];field_simp [ht.1.ne']
  have Hctr:|k t-1/t|≤Real.exp 1:=near_bound t ht.1 ht.2.le
  have H:=reg_identity q t ht.1
  rw [if_pos ht.2] at H
  rw [← (div_mul_cancel₀ (R q t) ht.1.ne'),abs_mul,abs_of_pos ht.1,H]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) ht.1.le
  rw [abs_neg,abs_mul]
  exact (add_le_add Hfu (mul_le_mul_of_nonneg_left Hctr (abs_nonneg _))).trans_eq (by ring)

theorem tail (q:ℝ) (hq:0<q):∀ t≥(1:ℝ), |R q t|≤(2/(1-Real.exp (-1)))*Real.exp (-(min q 1)*t):=by
  intro t ht
  have hp:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hden:1-Real.exp (-1)≤1-Real.exp (-t):=by gcongr
  have hE1:Real.exp (-q*t)≤Real.exp (-(min q 1)*t):=by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left q 1) (show 0≤t by linarith)]
  have hE2:Real.exp (-t)≤Real.exp (-(min q 1)*t):=by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (min_le_right q 1) (show 0≤t by linarith)]
  rw [R,if_neg (not_lt_of_ge ht),sub_zero,F,abs_div,abs_of_pos (hp.trans_le hden)]
  have Habs:|Real.exp (-q*t)-Real.exp (-t)|≤2*Real.exp (-(min q 1)*t):=by
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (Real.exp_nonneg _),abs_of_nonneg (Real.exp_nonneg _)]
    linarith
  exact (div_le_div_of_nonneg_right Habs (hp.le.trans hden)).trans ((div_le_div_of_nonneg_left (by positivity : 0≤2*Real.exp (-(min q 1)*t)) hp hden).trans_eq (by ring))

#print axioms reg_identity
#print axioms ctr_integrable
#print axioms reg_integral
#print axioms near
#print axioms tail
end HilbertHurwitzKernel
