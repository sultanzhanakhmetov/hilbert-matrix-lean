import TraceGammaIntegral
open Set Filter MeasureTheory
open scoped Topology
namespace HilbertBelowScalarIntegrals
open TraceGammaIntegral
set_option maxHeartbeats 1500000

noncomputable def u (d t:ℝ):ℝ:=frullani (1/2) d t

theorem frullani_swap (p q:ℝ):frullani p q=fun t=>-frullani q p t:=by
  funext t
  unfold frullani
  ring

theorem frullani_integrable_signed (p q:ℝ) (hp:0<p) (hq:0<q):IntegrableOn (frullani p q) (Ioi 0):=by
  by_cases h:p≤q
  · exact frullani_integrable hp h
  · rw [frullani_swap]
    exact (frullani_integrable hq (le_of_not_ge h)).neg

theorem frullani_integral_signed (p q:ℝ) (hp:0<p) (hq:0<q):
    (∫ t in Ioi (0:ℝ),frullani p q t)=Real.log (q/p):=by
  by_cases h:p≤q
  · exact frullani_integral hp h
  · rw [frullani_swap,integral_neg,frullani_integral hq (le_of_not_ge h)]
    rw [Real.log_div hp.ne' hq.ne',Real.log_div hq.ne' hp.ne']
    ring

theorem Qu_identity (d:ℝ) (hd:0<d):
    (1/2:ℝ)*(∫ t in Ioi (0:ℝ),t*(u d t)^2)=
      (1/2:ℝ)*Real.log ((1/2+d)^2/(2*d)):=by
  have E : (fun t:ℝ=>t*(u d t)^2)=ᵐ[volume.restrict (Ioi (0:ℝ))] fun t=>frullani 1 (1/2+d) t+frullani (2*d) (1/2+d) t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:0<t:=ht
    unfold u frullani
    rw [show -(1:ℝ)*t=(-1/2*t)+(-1/2*t) by ring,show -(1/2+d)*t=(-1/2*t)+(-d*t) by ring,show -(2*d)*t=(-d*t)+(-d*t) by ring]
    simp_rw [Real.exp_add]
    field_simp [hp.ne']
    <;> ring
  rw [integral_congr_ae E,integral_add (frullani_integrable_signed _ _ (by norm_num) (by positivity)) (frullani_integrable_signed _ _ (by positivity) (by positivity)),frullani_integral_signed _ _ (by norm_num) (by positivity),frullani_integral_signed _ _ (by positivity) (by positivity)]
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 2
  ring

theorem Ju_identity (d b:ℝ) (hd:0<d) (hb:0≤b):
    (∫ t in Ioi (0:ℝ),u d t*(Real.exp (-b*t)-1)/(1-Real.exp (-t)))=
    Real.log (Real.Gamma (1/2+b)*Real.Gamma d/(Real.Gamma (1/2)*Real.Gamma (d+b))) := by
  by_cases h:d≤1/2
  · have E:(fun t:ℝ=>u d t*(Real.exp (-b*t)-1)/(1-Real.exp (-t)))=positiveKernel d (1/2) b:=by
      funext t;unfold u positiveKernel frullani;ring
    rw [E,gamma_shift_integral d (1/2) b hd h hb]
  · have E:(fun t:ℝ=>u d t*(Real.exp (-b*t)-1)/(1-Real.exp (-t)))=fun t=>-positiveKernel (1/2) d b t:=by
      funext t;unfold u positiveKernel frullani;ring
    rw [E,integral_neg,gamma_shift_integral (1/2) d b (by norm_num) (le_of_not_ge h) hb]
    rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity)]
    ring

#print axioms frullani_integrable_signed
#print axioms frullani_integral_signed
#print axioms Qu_identity
#print axioms Ju_identity
end HilbertBelowScalarIntegrals
