import HilbertContinuationAnalytic
import HilbertBelowConstantSplit
open Complex Set Filter MeasureTheory
open scoped Topology
namespace HilbertContinuationISplit
open HilbertContinuationKernel HilbertContinuationIntegralDefinitions HilbertContinuationAnalytic
set_option maxHeartbeats 1600000

theorem damp_real (k:ℝ→ℝ) (hk:Measurable k) (hki:IntegrableOn k (Ioi 0)) (p:ℝ) (hp:0≤p):
    IntegrableOn (fun t=>k t*Real.exp (-p*t)) (Ioi 0):=by
  apply hki.abs.mono' (hk.mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [show 0<t from ht]))

theorem damp_complex (k:ℝ→ℝ) (hk:Measurable k) (hki:IntegrableOn k (Ioi 0)) (w:ℂ) (hw:0≤w.re):
    IntegrableOn (fun t:ℝ=>(k t:ℂ)*Complex.exp (-w*t)) (Ioi 0):=by
  apply hki.abs.mono' ((Complex.continuous_ofReal.measurable.comp hk).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change ‖(k t:ℂ)*Complex.exp (-w*t)‖ ≤ |k t|
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply Real.exp_le_one_iff.mpr
  simp [Complex.mul_re]
  nlinarith [show 0<t from ht]

noncomputable def RK (k:ℝ→ℝ) (k0:ℝ) (t:ℝ):ℝ:=k t/(2*Real.sinh (t/2))-(if t<1 then k0/t else 0)

theorem I_split (b:ℝ) (hb:0≤b) (w:ℂ) (hw:0≤w.re) (k:ℝ→ℝ) (k0:ℝ)
    (hk:Measurable k) (hki:IntegrableOn k (Ioi 0))
    (hR:IntegrableOn (RK k k0) (Ioi 0)) (hQ:IntegrableOn (fun t=>t*(k t)^2) (Ioi 0))
    (hV:∀ t>0,V w t=(k t:ℂ)) (hV0:V0 w=(k0:ℂ)):
    HilbertContinuationAnalytic.I b w =
      (((∫ t in Ioi (0:ℝ),RK k k0 t):ℝ):ℂ)+
      (((∫ t in Ioi (0:ℝ),k t*jmul b t):ℝ):ℂ)+
      (((∫ t in Ioi (0:ℝ),k t*Real.exp (-t/2)):ℝ):ℂ)-
      (∫ t in Ioi (0:ℝ),(k t:ℂ)*Complex.exp (-w*t))+
      (((1/2)*(∫ t in Ioi (0:ℝ),t*(k t)^2):ℝ):ℂ):=by
  have HJ:IntegrableOn (fun t=>k t*jmul b t) (Ioi 0):=by
    unfold jmul
    convert HilbertBelowConstantSplit.shift_integrable k hk hki b hb using 1
    funext t;ring
  have HD:=damp_real k hk hki (1/2) (by norm_num)
  have HD':IntegrableOn (fun t=>k t*Real.exp (-t/2)) (Ioi 0):=by
    convert HD using 1
    funext t;congr 2;ring
  have HC:=damp_complex k hk hki w hw
  have H1:IntegrableOn (fun t:ℝ=>(RK k k0 t:ℂ)) (Ioi 0):=hR.ofReal
  have H2:IntegrableOn (fun t:ℝ=>((k t*jmul b t:ℝ):ℂ)) (Ioi 0):=HJ.ofReal
  have H3:IntegrableOn (fun t:ℝ=>((k t*Real.exp (-t/2):ℝ):ℂ)) (Ioi 0):=HD'.ofReal
  have H5:IntegrableOn (fun t:ℝ=>(((1/2:ℝ)*(t*(k t)^2):ℝ):ℂ)) (Ioi 0):=(hQ.const_mul _).ofReal
  have E: F b w=ᵐ[volume.restrict (Ioi 0)] (fun t:ℝ=>(RK k k0 t:ℂ)+((k t*jmul b t:ℝ):ℂ)+((k t*Real.exp (-t/2):ℝ):ℂ)-(k t:ℂ)*Complex.exp (-w*t)+(((1/2:ℝ)*(t*(k t)^2):ℝ):ℂ)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold F K RK cut
    rw [hV t ht,hV0]
    by_cases h:t<1
    · simp [h];push_cast;ring
    · simp [h];push_cast;ring
  have H12:IntegrableOn (fun t:ℝ=>(RK k k0 t:ℂ)+((k t*jmul b t:ℝ):ℂ)) (Ioi 0):=H1.add H2
  have H123:IntegrableOn (fun t:ℝ=>(RK k k0 t:ℂ)+((k t*jmul b t:ℝ):ℂ)+((k t*Real.exp (-t/2):ℝ):ℂ)) (Ioi 0):=H12.add H3
  have H1234:IntegrableOn (fun t:ℝ=>(RK k k0 t:ℂ)+((k t*jmul b t:ℝ):ℂ)+((k t*Real.exp (-t/2):ℝ):ℂ)-(k t:ℂ)*Complex.exp (-w*t)) (Ioi 0):=H123.sub HC
  unfold HilbertContinuationAnalytic.I
  rw [integral_congr_ae E,integral_add H1234 H5,integral_sub H123 HC,integral_add H12 H3,integral_add H1 H2]
  simp_rw [integral_complex_ofReal,integral_const_mul]

#print axioms damp_real
#print axioms damp_complex
#print axioms I_split
end HilbertContinuationISplit
