import HilbertBelowScalarIntegrals
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
open Set Filter MeasureTheory
open scoped Topology
namespace HilbertBelowLogGammaKernel
open HilbertBelowScalarIntegrals TraceGammaIntegral
set_option maxHeartbeats 1500000

noncomputable def fu (q t:ℝ):ℝ:=frullani 1 q t-(q-1)*Real.exp (-t)

theorem fu_integrable (q:ℝ) (hq:0<q):IntegrableOn (fu q) (Ioi 0):=
  (frullani_integrable_signed 1 q (by norm_num) hq).sub ((integrableOn_exp_neg_Ioi 0).const_mul _)

theorem fu_integral (q:ℝ) (hq:0<q):
    (∫ t in Ioi (0:ℝ),fu q t)=Real.log q-(q-1):=by
  unfold fu
  rw [integral_sub (frullani_integrable_signed _ _ (by norm_num) hq) ((integrableOn_exp_neg_Ioi 0).const_mul _),
    frullani_integral_signed _ _ (by norm_num) hq,div_one,integral_const_mul,integral_exp_neg_Ioi_zero]
  ring

theorem fu_scaled (q:ℝ) (n:ℕ) (t:ℝ):
    fu q t*Real.exp (-(n:ℝ)*t)=frullani (1+n) (q+n) t-(q-1)*Real.exp (-(1+n:ℝ)*t):=by
  unfold fu frullani
  rw [show -(1+(n:ℝ))*t=(-1*t)+(-(n:ℝ)*t) by ring,show -(q+(n:ℝ))*t=(-q*t)+(-(n:ℝ)*t) by ring]
  simp_rw [Real.exp_add]
  ring

theorem fu_scaled_integrable (q:ℝ) (hq:0<q) (n:ℕ):
    IntegrableOn (fun t=>fu q t*Real.exp (-(n:ℝ)*t)) (Ioi 0):=by
  simp_rw [fu_scaled]
  have H:IntegrableOn (fun t:ℝ=>Real.exp (-(1+n:ℝ)*t)) (Ioi 0):=integrableOn_exp_mul_Ioi (by linarith [show 0≤(n:ℝ) by positivity]) 0
  exact (frullani_integrable_signed _ _ (by positivity) (by positivity)).sub (H.const_mul _)

theorem fu_scaled_integral (q:ℝ) (hq:0<q) (n:ℕ):
    (∫ t in Ioi (0:ℝ),fu q t*Real.exp (-(n:ℝ)*t))=
      Real.log ((q+n)/(1+n))-(q-1)/(1+n):=by
  simp_rw [fu_scaled]
  have H:IntegrableOn (fun t:ℝ=>Real.exp (-(1+n:ℝ)*t)) (Ioi 0):=integrableOn_exp_mul_Ioi (by linarith [show 0≤(n:ℝ) by positivity]) 0
  rw [integral_sub (frullani_integrable_signed _ _ (by positivity) (by positivity)) (H.const_mul _),
    frullani_integral_signed _ _ (by positivity) (by positivity),integral_const_mul,integral_exp_mul_Ioi (by linarith [show 0≤(n:ℝ) by positivity]) 0]
  simp only [mul_zero,Real.exp_zero,neg_div,div_neg,neg_neg]
  ring

#print axioms fu_integrable
#print axioms fu_integral
#print axioms fu_scaled
#print axioms fu_scaled_integrable
#print axioms fu_scaled_integral
end HilbertBelowLogGammaKernel
