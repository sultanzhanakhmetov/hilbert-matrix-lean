import HilbertBelowLogGammaKernel
import GreenSmoothSymbol
import Mathlib.Analysis.Analytic.IsolatedZeros
open Set Filter MeasureTheory
open scoped Topology
namespace HilbertBelowGammaDominated
open HilbertBelowLogGammaKernel HilbertBelowScalarIntegrals TraceGammaIntegral
set_option maxHeartbeats 1500000

noncomputable def A (q t:ℝ):ℝ:=Real.exp (-t)-Real.exp (-q*t)
noncomputable def G (q t:ℝ):ℝ:=dslope (A q) 0 t-(q-1)*Real.exp (-t)

theorem A_analytic (q t:ℝ):AnalyticAt ℝ (A q) t:=by
  unfold A
  fun_prop

theorem dslope_analytic (q t:ℝ):AnalyticAt ℝ (dslope (A q) 0) t:=by
  by_cases ht:t=0
  · subst t
    obtain ⟨p,hp⟩:=A_analytic q 0
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  · have H:AnalyticAt ℝ (fun t=>A q t/t) t:=(A_analytic q t).div analyticAt_id ht
    apply H.congr
    filter_upwards [isOpen_ne.mem_nhds ht] with z hz
    simp [dslope_of_ne _ hz,slope_def_field,A]

theorem G_contDiff (q:ℝ):ContDiff ℝ 1 (G q):=by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  unfold G
  have H:AnalyticAt ℝ (fun t:ℝ=>(q-1)*Real.exp (-t)) t:=by fun_prop
  exact ((dslope_analytic q t).sub H).contDiffAt

theorem G_zero (q:ℝ):G q 0=0:=by
  unfold G
  have H:HasDerivAt (A q) (q-1) 0:=by
    unfold A
    convert ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_id (0:ℝ)).neg).sub
      ((Real.hasDerivAt_exp (-q*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul (-q))) using 1 <;> simp <;> ring
  rw [dslope_same,H.deriv]
  norm_num

theorem G_eq (q t:ℝ) (ht:0<t):G q t=fu q t:=by
  unfold G fu frullani
  rw [dslope_of_ne _ ht.ne',slope_def_field,sub_zero]
  simp [A]

theorem G_lipschitz (q:ℝ):∃ M≥0,∀ t∈Icc (0:ℝ) 1,|G q t|≤M*t:=by
  have HC:Continuous (deriv (G q)):=(G_contDiff q).continuous_deriv (by norm_num)
  obtain ⟨M,hM,HM⟩:=GreenSmoothSymbol.compact_bound _ HC.continuousOn
  refine ⟨M,hM,?_⟩
  intro t ht
  have H:‖G q t-G q 0‖≤M*‖t-0‖:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun x _=>(G_contDiff q).differentiable (by norm_num) x)
    (fun x hx=>by simpa [Real.norm_eq_abs] using HM x ⟨hx.1,by linarith [hx.2]⟩)
    (by norm_num) ht
  simpa [G_zero,Real.norm_eq_abs,abs_of_nonneg ht.1] using H

theorem fu_over_integrable (q:ℝ) (hq:0<q):
    IntegrableOn (fun t=>fu q t/(1-Real.exp (-t))) (Ioi 0):=by
  obtain ⟨M,hM,HM⟩:=G_lipschitz q
  have Hmeas:Measurable (fun t:ℝ=>fu q t/(1-Real.exp (-t))):=by unfold fu frullani;fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
  constructor
  · have HI:IntegrableOn (fun _:ℝ=>M*Real.exp 1) (Ioc 0 1):=integrableOn_const (by simp)
    apply HI.mono' Hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hden:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [ht.1]))
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hden,← G_eq q t ht.1]
    have Hden : t*Real.exp (-1)≤1-Real.exp (-t):=by
      have H:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_nonneg (-t))
      rw [add_mul,one_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero] at H
      have H2:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -1≤-t by linarith [ht.2])) ht.1.le
      linarith
    refine (div_le_div_of_nonneg_right (HM t ⟨ht.1.le,ht.2⟩) hden.le).trans ?_
    refine (div_le_div_of_nonneg_left (mul_nonneg hM ht.1.le) (mul_pos ht.1 (Real.exp_pos _)) Hden).trans_eq ?_
    rw [Real.exp_neg]
    field_simp [ht.1.ne']
  · have hp:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have HI:=((fu_integrable q hq).mono_set (Ioi_subset_Ioi (by norm_num: (0:ℝ)≤1))).abs.div_const (1-Real.exp (-1))
    apply HI.mono' Hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have H:1-Real.exp (-1)≤1-Real.exp (-t):=by gcongr;exact ht.le
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (hp.le.trans H)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hp H

#print axioms G_contDiff
#print axioms G_zero
#print axioms G_eq
#print axioms G_lipschitz
#print axioms fu_over_integrable
end HilbertBelowGammaDominated
