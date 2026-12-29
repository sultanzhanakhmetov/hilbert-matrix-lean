import Mathlib
open Set Filter MeasureTheory
open scoped Topology
namespace HilbertBelowCounterterm
set_option maxHeartbeats 1500000

noncomputable def k (t:ℝ):ℝ:=Real.exp (-t)/(1-Real.exp (-t))
noncomputable def P (t:ℝ):ℝ:=Real.log (1-Real.exp (-t))

theorem k_deriv (t:ℝ) (ht:0<t):HasDerivAt P (k t) t:=by
  have hp:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold P k
  convert (Real.hasDerivAt_log hp.ne').comp t (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_sub 1) using 1 <;> simp [id] <;> ring

theorem P_lim : Tendsto P atTop (𝓝 0):=by
  have H:=Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have E: Tendsto (fun t:ℝ=>1-Real.exp (-t)) atTop (𝓝 1):=by simpa using H.const_sub 1
  simpa [P,Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp E

theorem quotient_lim : Tendsto (fun t:ℝ=>P t-Real.log t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have H:HasDerivAt (fun t:ℝ=>1-Real.exp (-t)) 1 0:=by
    convert (((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_id (0:ℝ)).neg).const_sub 1) using 1 <;> simp [id]
  have HH := hasDerivAt_iff_tendsto_slope.mp H
  have HE : Tendsto (fun t:ℝ=>(1-Real.exp (-t))/t) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    apply (HH.mono_left (nhdsWithin_mono _ (fun t ht=>ne_of_gt (show 0<t from ht)))).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope_def_field]
  have HL:= (Real.continuousAt_log one_ne_zero).tendsto.comp HE
  simp only [Real.log_one] at HL
  apply HL.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp:0<t:=ht
  unfold P
  change Real.log ((1-Real.exp (-t))/t)=_
  rw [Real.log_div (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne' hp.ne']

theorem near_bound (t:ℝ) (ht:0<t) (ht1:t≤1):|k t-1/t|≤Real.exp 1:=by
  have he:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have H1:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (Real.exp_nonneg (-t))
  rw [add_mul,one_mul,← Real.exp_add,add_neg_cancel,Real.exp_zero] at H1
  have H2:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (show 0≤1+t by linarith)
  have H3:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -1≤-t by linarith)) ht.le
  have Hden:t^2*Real.exp (-1)≤t*(1-Real.exp (-t)):=by nlinarith [mul_le_mul_of_nonneg_left H3 ht.le,mul_le_mul_of_nonneg_left (show t*Real.exp (-t)≤1-Real.exp (-t) by linarith) ht.le]
  unfold k
  rw [show Real.exp (-t)/(1-Real.exp (-t))-1/t=((1+t)*Real.exp (-t)-1)/(t*(1-Real.exp (-t))) by field_simp [ht.ne',he.ne'];ring]
  rw [abs_div,abs_of_pos (mul_pos ht he),abs_of_nonpos (by linarith [H1])]
  have Hnum: -((1+t)*Real.exp (-t)-1)≤t^2:=by nlinarith [H2]
  refine (div_le_div_of_nonneg_right Hnum (mul_pos ht he).le).trans ?_
  refine (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) Hden).trans_eq ?_
  rw [Real.exp_neg]
  field_simp [ht.ne']

theorem near_integrable:IntegrableOn (fun t:ℝ=>k t-1/t) (Ioc 0 1):=by
  have H:IntegrableOn (fun _:ℝ=>Real.exp 1) (Ioc 0 1):=integrableOn_const (by simp)
  have hm:Measurable (fun t:ℝ=>k t-1/t):=by unfold k;fun_prop
  apply H.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs]
  exact near_bound t ht.1 ht.2

theorem tail_integrable:IntegrableOn k (Ioi 1):=by
  have hp:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have H:= (integrableOn_exp_neg_Ioi 1).div_const (1-Real.exp (-1))
  have HM:Measurable k:=by unfold k;fun_prop
  apply H.mono' HM.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have Hden:1-Real.exp (-1)≤1-Real.exp (-t):=by gcongr;exact ht.le
  unfold k
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Real.exp_nonneg _) (hp.le.trans Hden))]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hp Hden

theorem counterterm_zero:
    (∫ t in Ioi (0:ℝ), k t-(if t<1 then 1/t else 0))=0:=by
  have Hnear:IntervalIntegrable (fun t=>k t-1/t) volume 0 1:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr near_integrable
  have Hder (t:ℝ) (ht:t∈Ioo (0:ℝ) 1):HasDerivAt (fun t=>P t-Real.log t) (k t-1/t) t:=by
    convert (k_deriv t ht.1).sub (Real.hasDerivAt_log ht.1.ne') using 1 <;> ring
  have H1:Tendsto (fun t:ℝ=>P t-Real.log t) (𝓝[<] (1:ℝ)) (𝓝 (P 1)):=by
    have H:ContinuousAt (fun t:ℝ=>P t-Real.log t) 1:=(k_deriv 1 (by norm_num)).continuousAt.sub (Real.continuousAt_log (by norm_num))
    simpa using H.tendsto.mono_left nhdsWithin_le_nhds
  have HN:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num: (0:ℝ)<1) Hder Hnear quotient_lim H1
  rw [intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1),sub_zero] at HN
  have HT:=integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht=>k_deriv t (by linarith [show 1≤t from ht])) tail_integrable P_lim
  have HN' : (∫ t in Ioo (0:ℝ) 1,k t-1/t)=P 1:=by rw [← integral_Ioc_eq_integral_Ioo,HN]
  have Hnear' : (fun t:ℝ=>k t-(if t<1 then 1/t else 0))=ᵐ[volume.restrict (Ioo 0 1)] fun t=>k t-1/t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [if_pos ht.2]
  have Htail':(fun t:ℝ=>k t-(if t<1 then 1/t else 0))=ᵐ[volume.restrict (Ici 1)] k:=by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [if_neg (not_lt_of_ge ht),sub_zero]
  have HI:IntegrableOn (fun t:ℝ=>k t-1/t) (Ioo 0 1):=(integrableOn_Ioc_iff_integrableOn_Ioo).mp near_integrable
  have HTi:IntegrableOn k (Ici 1):=(integrableOn_Ici_iff_integrableOn_Ioi).mpr tail_integrable
  have HE:Ioo (0:ℝ) 1∪Ici 1=Ioi 0:=by
    ext t
    constructor
    · rintro (h|h)
      · exact h.1
      · exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1) h
    · intro h
      by_cases h1:t<1
      · exact Or.inl ⟨h,h1⟩
      · exact Or.inr (le_of_not_gt h1)
  have HD:Disjoint (Ioo (0:ℝ) 1) (Ici 1):=by
    rw [Set.disjoint_left];intro t ht hs;exact not_lt_of_ge hs ht.2
  rw [← HE,setIntegral_union HD measurableSet_Ici (HI.congr Hnear'.symm) (HTi.congr Htail'.symm),integral_congr_ae Hnear',integral_congr_ae Htail',HN',integral_Ici_eq_integral_Ioi,HT]
  ring

#print axioms counterterm_zero
end HilbertBelowCounterterm
