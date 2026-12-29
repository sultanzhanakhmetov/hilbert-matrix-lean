import HilbertMellinRegularizedDerivative
open Complex MeasureTheory Set
namespace HilbertMellinNormalizedReal
open HilbertMellinRegularizedDerivative
set_option maxHeartbeats 1300000

theorem cutoff_integral (s c:ℝ) (hs:0<s):
    (∫ t in Ioi (0:ℝ), t^(s-1)*(if t<1 then c else 0))=c/s:=by
  have E:(fun t:ℝ=>t^(s-1)*(if t<1 then c else 0))=(Iio 1).indicator (fun t=> c*t^(s-1)):=by
    funext t
    by_cases ht:t<1 <;> simp [ht,indicator_of_mem,indicator_of_notMem,mul_comm]
  rw [E,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,integral_const_mul,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1),
    integral_rpow (Or.inl (by linarith)),Real.zero_rpow (by linarith: s-1+1≠0)]
  simp
  ring

theorem cutoff_integrable (s c:ℝ) (hs:0<s):
    IntegrableOn (fun t:ℝ=> t^(s-1)*(if t<1 then c else 0)) (Ioi 0):=by
  have E:(fun t:ℝ=>t^(s-1)*(if t<1 then c else 0))=(Iio 1).indicator (fun t=> c*t^(s-1)):=by
    funext t
    by_cases ht:t<1 <;> simp [ht,indicator_of_mem,indicator_of_notMem,mul_comm]
  rw [E,IntegrableOn,integrable_indicator_iff measurableSet_Iio,IntegrableOn,Measure.restrict_restrict measurableSet_Iio,Set.inter_comm,Ioi_inter_Iio]
  have HH:IntegrableOn (fun t:ℝ=>t^(s-1)) (Ioo (0:ℝ) 1):=(intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ)≤1)).mp (intervalIntegral.intervalIntegrable_rpow' (r:=s-1) (by linarith))
  exact HH.const_mul c

theorem mellin_real (f:ℝ→ℝ) (s:ℝ):
    mellin (fun t=>(f t:ℂ)) (s:ℂ)=((∫ t in Ioi (0:ℝ),t^(s-1)*f t:ℝ):ℂ):=by
  unfold mellin
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_cpow (le_of_lt ht),smul_eq_mul,← Complex.ofReal_mul]

theorem normalized_eq_real (f:ℝ→ℝ) (s c:ℝ) (hs:0<s)
    (HF:IntegrableOn (fun t:ℝ=>t^(s-1)*f t) (Ioi 0)):
    normalized (fun t:ℝ=>((f t-(if t<1 then c else 0)):ℂ)) (c:ℂ) (s:ℂ)=
      (((∫ t in Ioi (0:ℝ),t^(s-1)*f t)/Real.Gamma s:ℝ):ℂ):=by
  let R:=fun t:ℝ=>f t-(if t<1 then c else 0)
  have E: (∫ t in Ioi (0:ℝ),t^(s-1)*R t)=(∫ t in Ioi (0:ℝ),t^(s-1)*f t)-c/s:=by
    simp_rw [R,mul_sub]
    rw [integral_sub HF (cutoff_integrable s c hs),cutoff_integral s c hs]
  have ER:(fun t:ℝ=>(f t:ℂ)-((if t<1 then c else 0:ℝ):ℂ))=(fun t:ℝ=>(R t:ℂ)):=by
    funext t;unfold R;push_cast;split_ifs <;> simp_all
  rw [ER]
  rw [normalized,mellin_real,E,Complex.Gamma_add_one _ (by exact_mod_cast hs.ne'),Complex.Gamma_ofReal]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne',Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hs).ne']
  ring

#print axioms cutoff_integral
#print axioms cutoff_integrable
#print axioms mellin_real
#print axioms normalized_eq_real
end HilbertMellinNormalizedReal
