import HilbertHurwitzMellinSeries
import HilbertMellinIntegrableGeometric
import HilbertHurwitzMellinAnalytic
import Mathlib.NumberTheory.LSeries.HurwitzZeta
open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology
namespace HilbertHurwitzMellinIdentity
open HilbertHurwitzKernel HilbertHurwitzMellinAnalytic HilbertMellinRegularizedDerivative
set_option maxHeartbeats 1800000

noncomputable def hz (q:ℝ) (s:ℂ):ℂ:=HurwitzZeta.hurwitzZeta (q:UnitAddCircle) s
noncomputable def diff (q:ℝ) (s:ℂ):ℂ:=hz q s-hz 1 s

theorem normalized_diff (q s:ℝ) (hq:0<q) (hq1:q≤1) (hs:1<s):
    normalized (fun t=>(R q t:ℂ)) (1-(q:ℂ)) (s:ℂ)=diff q s:=by
  let A:=fun p:ℝ=>∑' n:ℕ,(p+n)^(-s)
  have hsum (p:ℝ) (hp:0<p) (hp1:p≤1):
      (A p:ℂ)=hz p s:=by
    have H:=HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (show p∈Icc (0:ℝ) 1 from ⟨hp.le,hp1⟩) (s:=(s:ℂ)) (by simpa)
    have HS: HasSum (fun n:ℕ=>((p+n)^(-s):ℝ)) (A p):=by
      apply Summable.hasSum
      have HN:=HilbertHurwitzMellinSeries.sum_norm_integral p s hp hs
      have E (n:ℕ):(∫ t in Ioi (0:ℝ),‖HilbertHurwitzMellinSeries.term p s n t‖)=(p+n)^(-s)*Real.Gamma s:=by
        rw [← HilbertHurwitzMellinSeries.term_integral p s hp (by linarith) n]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (show 0≤HilbertHurwitzMellinSeries.term p s n t by unfold HilbertHurwitzMellinSeries.term;exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _))]
      simp_rw [E] at HN
      have Hne:(Real.Gamma s)≠0:=(Real.Gamma_pos_of_pos (by linarith)).ne'
      simpa only [mul_assoc,mul_inv_cancel₀ Hne,mul_one] using HN.mul_right (Real.Gamma s)⁻¹
    have HC:=Complex.ofRealCLM.hasSum HS
    apply HasSum.unique HC
    apply H.congr_fun
    intro n
    have hp':0<p+(n:ℝ):=by positivity
    simp only [Complex.ofRealCLM_apply]
    rw [Real.rpow_neg hp'.le,Complex.ofReal_inv,Complex.ofReal_cpow hp'.le,one_div]
    congr 2 <;> push_cast <;> ring
  have Hcut: ∫ t in Ioi (0:ℝ), t^(s-1)*(if t<1 then 1-q else 0)=(1-q)/s:=by
    have E:(fun t:ℝ=>t^(s-1)*(if t<1 then 1-q else 0))=(Iio 1).indicator (fun t=> (1-q)*t^(s-1)):=by
      funext t
      by_cases ht:t<1 <;> simp [ht,indicator_of_mem,indicator_of_notMem,mul_comm]
    rw [E,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,integral_const_mul,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1),
      integral_rpow (Or.inl (by linarith)),Real.zero_rpow (by linarith: s-1+1≠0)]
    simp
    ring
  have HI (p:ℝ) (hp:0<p):IntegrableOn (fun t=>t^(s-1)*(Real.exp (-p*t)/(1-Real.exp (-t)))) (Ioi 0):=HilbertMellinIntegrableGeometric.G_integrable p s hp hs
  have HC:IntegrableOn (fun t:ℝ=>t^(s-1)*(if t<1 then 1-q else 0)) (Ioi 0):=by
    have E:(fun t:ℝ=>t^(s-1)*(if t<1 then 1-q else 0))=(Iio 1).indicator (fun t=> (1-q)*t^(s-1)):=by
      funext t
      by_cases ht:t<1 <;> simp [ht,indicator_of_mem,indicator_of_notMem,mul_comm]
    rw [E,IntegrableOn,integrable_indicator_iff measurableSet_Iio,IntegrableOn,Measure.restrict_restrict measurableSet_Iio,Set.inter_comm,Ioi_inter_Iio]
    have HH:IntegrableOn (fun t:ℝ=>t^(s-1)) (Ioo (0:ℝ) 1):=(intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num: (0:ℝ)≤1)).mp (intervalIntegral.intervalIntegrable_rpow' (r:=s-1) (by linarith))
    exact HH.const_mul (1-q)
  have HM:mellin (fun t=>(R q t:ℂ)) (s:ℂ)=
    ((∫ t in Ioi (0:ℝ),t^(s-1)*R q t:ℝ):ℂ):=by
    unfold mellin
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_cpow (le_of_lt ht),smul_eq_mul,← Complex.ofReal_mul]
  have HR:(∫ t in Ioi (0:ℝ),t^(s-1)*R q t)=
      (A q-A 1)*Real.Gamma s-(1-q)/s:=by
    have E: (fun t=>t^(s-1)*R q t)=
      (fun t=>t^(s-1)*(Real.exp (-q*t)/(1-Real.exp (-t)))-t^(s-1)*(Real.exp (-1*t)/(1-Real.exp (-t)))-t^(s-1)*(if t<1 then 1-q else 0)):=by
      funext t
      unfold R F
      rw [neg_one_mul]
      ring
    have Hsub:IntegrableOn (fun t=>t^(s-1)*(Real.exp (-q*t)/(1-Real.exp (-t)))-t^(s-1)*(Real.exp (-1*t)/(1-Real.exp (-t)))) (Ioi 0):=(HI q hq).sub (HI 1 (by norm_num))
    rw [E,integral_sub Hsub HC,integral_sub (HI q hq) (HI 1 (by norm_num)),
      HilbertHurwitzMellinSeries.series_integral q s hq hs,HilbertHurwitzMellinSeries.series_integral 1 s (by norm_num) hs,Hcut]
    unfold A
    ring
  rw [normalized,HM,HR,Complex.Gamma_add_one _ (by exact_mod_cast (show s≠0 by linarith)),Complex.Gamma_ofReal]
  unfold diff
  rw [← hsum q hq hq1,← hsum 1 (by norm_num) (by norm_num)]
  push_cast
  field_simp [ofReal_ne_zero.mpr (show s≠0 by linarith),ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith:0<s)).ne']
  ring

#print axioms normalized_diff
end HilbertHurwitzMellinIdentity
