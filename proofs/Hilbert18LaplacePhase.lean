import TanhTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
open Complex MeasureTheory Filter Set
open scoped Topology
namespace Hilbert18LaplacePhase
open TanhTransform
set_option maxHeartbeats 1500000

theorem exp_cos_integral (a c:ℝ) (hc:0<c) :
    (∫ t in Ioi (0:ℝ),Real.exp (-c*t)*Real.cos (a*t))=c/(c^2+a^2) := by
  let z:ℂ:=-(c:ℂ)+(a:ℂ)*I
  have hz:z.re<0:=by dsimp [z];simp;linarith
  have H:=integral_exp_mul_complex_Ioi hz 0
  simp only [ofReal_zero,mul_zero,exp_zero,neg_div] at H
  have Hr:=integral_re (integrableOn_exp_mul_complex_Ioi hz 0)
  change (∫ t in Ioi (0:ℝ),(exp (z*t)).re)=(∫ t in Ioi (0:ℝ),exp (z*t)).re at Hr
  rw [H] at Hr
  have E(t:ℝ):(exp (z*t)).re=Real.exp (-c*t)*Real.cos (a*t):=by rw [exp_re];dsimp [z];simp [mul_comm]
  simp_rw [E] at Hr
  rw [Hr,neg_re,one_div,inv_re]
  dsimp [z]
  simp [normSq_apply,pow_two,neg_div]

theorem sin_div_integrable (a c:ℝ) (hc:0<c):
    IntegrableOn (fun t:ℝ=>Real.exp (-c*t)*Real.sin (a*t)/t) (Ioi 0) := by
  apply Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul |a|) ((by fun_prop : Measurable (fun t:ℝ=>Real.exp (-c*t)*Real.sin (a*t)/t)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hp:0<t:=ht
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x:=a*t)) (Real.exp_pos _).le).trans_eq (by rw [abs_mul,abs_of_pos hp];ring)

theorem sin_div_deriv (a c:ℝ) (hc:0<c):
    HasDerivAt (fun x:ℝ=>∫ t in Ioi (0:ℝ),Real.exp (-c*t)*Real.sin (x*t)/t) (c/(c^2+a^2)) a := by
  let F:ℝ→ℝ→ℝ:=fun x t=>Real.exp (-c*t)*Real.sin (x*t)/t
  let F':ℝ→ℝ→ℝ:=fun x t=>Real.exp (-c*t)*Real.cos (x*t)
  have Hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F')
    (bound:=fun t=>Real.exp (-c*t)) (μ:=volume.restrict (Ioi (0:ℝ))) (ε:=1)
    (by norm_num) ?_ (sin_div_integrable a c hc) ?_ ?_ (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0) ?_).2
  · rw [show (∫ t in Ioi (0:ℝ),F' a t)=c/(c^2+a^2) from exp_cos_integral a c hc] at Hd
    exact Hd
  · filter_upwards with x
    dsimp [F];exact (by fun_prop : Measurable (fun t:ℝ=>Real.exp (-c*t)*Real.sin (x*t)/t)).aestronglyMeasurable
  · dsimp [F'];fun_prop
  · filter_upwards with t
    intro x _
    dsimp [F']
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (x*t)) (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro x _
    have hp:0<t:=ht
    dsimp [F,F']
    convert ((((Real.hasDerivAt_sin (x*t)).comp x ((hasDerivAt_id x).mul_const t)).const_mul (Real.exp (-c*t))).div_const t) using 1
    field_simp [hp.ne']

theorem sin_div_integral (a c:ℝ) (hc:0<c):
    (∫ t in Ioi (0:ℝ),Real.exp (-c*t)*Real.sin (a*t)/t)=Real.arctan (a/c) := by
  let g:=fun x:ℝ=>(∫ t in Ioi (0:ℝ),Real.exp (-c*t)*Real.sin (x*t)/t)-Real.arctan (x/c)
  have H (x:ℝ):HasDerivAt g 0 x:=by
    have H1:=sin_div_deriv x c hc
    have H2:= (Real.hasDerivAt_arctan (x/c)).comp x ((hasDerivAt_id x).div_const c)
    have H2' : HasDerivAt (fun x:ℝ=>Real.arctan (x/c)) (c/(c^2+x^2)) x := by
      convert H2 using 1
      field_simp [hc.ne',show c^2+x^2≠0 by positivity]
    simpa [g] using H1.sub H2'
  have H0:=is_const_of_deriv_eq_zero (show Differentiable ℝ g from fun x=>(H x).differentiableAt) (fun x=>(H x).deriv) a 0
  have Hz:g 0=0:=by simp [g]
  rw [Hz] at H0
  exact sub_eq_zero.mp H0

#print axioms exp_cos_integral
#print axioms sin_div_integrable
#print axioms sin_div_deriv
#print axioms sin_div_integral
end Hilbert18LaplacePhase
