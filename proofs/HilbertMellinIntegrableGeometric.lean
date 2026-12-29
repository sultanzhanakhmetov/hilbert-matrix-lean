import HilbertWeightedMellinSeries
open Set Filter MeasureTheory
open scoped Topology
namespace HilbertMellinIntegrableGeometric
set_option maxHeartbeats 1200000

noncomputable def G (q t:ℝ):ℝ:=Real.exp (-q*t)/(1-Real.exp (-t))
noncomputable def W (q t:ℝ):ℝ:=Real.exp (-q*t)*Real.exp (-t)/(1-Real.exp (-t))^2

theorem den_lower (t:ℝ) (ht:0<t) (ht1:t≤1):t*Real.exp (-1)≤1-Real.exp (-t):=by
  have H:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_nonneg (-t))
  rw [add_mul,one_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero] at H
  have H2:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -1≤-t by linarith)) ht.le
  linarith

theorem G_integrable (q s:ℝ) (hq:0<q) (hs:1<s):
    IntegrableOn (fun t=>t^(s-1)*G q t) (Ioi 0):=by
  have HM:Measurable (fun t=>t^(s-1)*G q t):=by unfold G;fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
  constructor
  · have HB:IntegrableOn (fun t:ℝ=>Real.exp 1*t^(s-2)) (Ioc 0 1):=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num: (0:ℝ)≤1)).mp (intervalIntegral.intervalIntegrable_rpow' (r:=s-2) (by linarith))).const_mul _
    apply HB.mono' HM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hden:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [ht.1]))
    have Hexp:Real.exp (-q*t)≤1:=Real.exp_le_one_iff.mpr (by nlinarith [hq,ht.1])
    unfold G
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (div_nonneg (Real.exp_nonneg _) hden.le))]
    have H:Real.exp (-q*t)/(1-Real.exp (-t))≤1/(t*Real.exp (-1)):=
      (div_le_div_of_nonneg_right Hexp hden.le).trans (div_le_div_of_nonneg_left zero_le_one (mul_pos ht.1 (Real.exp_pos _)) (den_lower t ht.1 ht.2))
    refine (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    rw [Real.exp_neg,show 1/(t*(Real.exp 1)⁻¹)=Real.exp 1*t⁻¹ by field_simp [ht.1.ne'],
      show t^(s-1)*(Real.exp 1*t⁻¹)=Real.exp 1*(t^(s-1)*t⁻¹) by ring,← Real.rpow_neg_one,← Real.rpow_add ht.1]
    congr 2 <;> ring
  · have hden:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have HB:=((HilbertHurwitzMellinSeries.term_integrable q s hq (by linarith) 0).mono_set (Ioi_subset_Ioi (by norm_num: (0:ℝ)≤1))).div_const (1-Real.exp (-1))
    apply HB.mono' HM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have H:1-Real.exp (-1)≤1-Real.exp (-t):=by gcongr;exact ht.le
    have htpos:0<t:=by linarith [show 1<t from ht]
    unfold G
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg htpos.le _) (div_nonneg (Real.exp_nonneg _) (hden.le.trans H))),HilbertHurwitzMellinSeries.term, Nat.cast_zero,add_zero,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_nonneg _) hden H) (Real.rpow_nonneg htpos.le _)

theorem W_integrable (q s:ℝ) (hq:0<q) (hs:2<s):
    IntegrableOn (fun t=>t^(s-1)*W q t) (Ioi 0):=by
  have HM:Measurable (fun t=>t^(s-1)*W q t):=by unfold W;fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
  constructor
  · have HB:IntegrableOn (fun t:ℝ=>Real.exp 2*t^(s-3)) (Ioc 0 1):=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num: (0:ℝ)≤1)).mp (intervalIntegral.intervalIntegrable_rpow' (r:=s-3) (by linarith))).const_mul _
    apply HB.mono' HM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hden:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [ht.1]))
    have Hexp:Real.exp (-q*t)*Real.exp (-t)≤1:=by
      rw [← Real.exp_add];apply Real.exp_le_one_iff.mpr;nlinarith [hq,ht.1]
    have Hden:0<t*Real.exp (-1):=mul_pos ht.1 (Real.exp_pos _)
    have Hsq:(t*Real.exp (-1))^2≤(1-Real.exp (-t))^2:=sq_le_sq' (by linarith) (den_lower t ht.1 ht.2)
    unfold W
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (div_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (sq_nonneg _)))]
    have H:Real.exp (-q*t)*Real.exp (-t)/(1-Real.exp (-t))^2≤1/(t*Real.exp (-1))^2:=
      (div_le_div_of_nonneg_right Hexp (sq_nonneg _)).trans (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos Hden) Hsq)
    refine (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    have EE:Real.exp (-1)^2=(Real.exp 2)⁻¹:=by rw [← Real.exp_nat_mul,← Real.exp_neg];congr 1;ring
    rw [mul_pow,EE,show 1/(t^2*(Real.exp 2)⁻¹)=Real.exp 2*(t^2)⁻¹ by field_simp [ht.1.ne'],
      show t^(s-1)*(Real.exp 2*(t^2)⁻¹)=Real.exp 2*(t^(s-1)*(t^2)⁻¹) by ring,
      ← Real.rpow_natCast,← Real.rpow_neg ht.1.le,← Real.rpow_add ht.1]
    congr 2 <;> norm_num <;> ring
  · have hden:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have HB:=((HilbertHurwitzMellinSeries.term_integrable (q+1) s (by linarith) (by linarith) 0).mono_set (Ioi_subset_Ioi (by norm_num: (0:ℝ)≤1))).div_const ((1-Real.exp (-1))^2)
    apply HB.mono' HM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have H:1-Real.exp (-1)≤1-Real.exp (-t):=by gcongr;exact ht.le
    have Hsq:(1-Real.exp (-1))^2≤(1-Real.exp (-t))^2:=sq_le_sq' (by linarith) H
    have htpos:0<t:=by linarith [show 1<t from ht]
    unfold W
    rw [Real.norm_of_nonneg (by positivity),HilbertHurwitzMellinSeries.term,Nat.cast_zero,add_zero,← Real.exp_add,mul_div_assoc]
    rw [show -q*t+(-t)=-(q+1)*t by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_nonneg _) (sq_pos_of_pos hden) Hsq) (Real.rpow_nonneg htpos.le _)

#print axioms den_lower
#print axioms G_integrable
#print axioms W_integrable
end HilbertMellinIntegrableGeometric
