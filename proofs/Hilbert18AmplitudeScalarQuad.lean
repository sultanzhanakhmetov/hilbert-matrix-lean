import Hilbert18AmplitudeMomentQuad
import Hilbert18ConstantContinuous
import HilbertBelowKernelRegular
open Set Filter MeasureTheory
namespace Hilbert18AmplitudeScalarQuad
open HilbertStatement HilbertCriticalConstants Hilbert18UniformPositiveRate Hilbert18AmplitudeIntegralBounds Hilbert18AmplitudeMomentQuad HilbertBelowKernelRegular ReferenceSymbolAnalytic
set_option maxHeartbeats 850000

noncomputable def S (a:ℝ):ℝ:=HilbertBelowKernelRegular.A Real.pi a/4

theorem S_zero:S 0=Real.pi^2/8:=by
  unfold S HilbertBelowKernelRegular.A
  rw [mul_zero,zero_div,zero_pow (by norm_num:2≠0),D_zero]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem S_eq (a:ℝ)(ha:a≠0):S a=(Real.cosh (Real.pi*a)-1)/(4*a^2):=by
  unfold S
  rw [A_eq _ _ ha]
  ring

theorem S_pos (a:ℝ):0<S a:=by
  by_cases h:a=0
  · rw [h,S_zero];positivity
  · rw [S_eq _ h]
    have H:0<Real.pi*a ∨ Real.pi*a<0:=lt_or_gt_of_ne (mul_ne_zero Real.pi_ne_zero h).symm
    have HH:1<Real.cosh (Real.pi*a):=by
      rw [← Real.cosh_zero]
      rcases H with H|H
      · exact Real.cosh_lt_cosh.mpr (by simpa [abs_of_pos H] using H)
      · exact Real.cosh_lt_cosh.mpr (by simp [abs_of_neg H];linarith)
    exact div_pos (sub_pos.mpr HH) (by positivity)

theorem S_analytic (a:ℝ):AnalyticAt ℝ S a:=by
  have H:AnalyticAt ℝ (HilbertBelowKernelRegular.A Real.pi) a:=by
    unfold HilbertBelowKernelRegular.A
    exact analyticAt_const.mul ((D_analytic 0 _).comp (by fun_prop (disch:=exact Real.pi_ne_zero)))
  exact H.div analyticAt_const (by norm_num: (4:ℝ)≠0)

theorem logS_even(a:ℝ):Real.log (S (-a))=Real.log (S a):=by
  by_cases ha:a=0
  · simp [ha]
  · rw [S_eq _ ha,S_eq _ (neg_ne_zero.mpr ha),neg_sq,show Real.pi*(-a)= -(Real.pi*a) by ring,Real.cosh_neg]

theorem even_analytic_quad (f:ℝ→ℝ)(hf:∀ x,AnalyticAt ℝ f x)(he:∀ x,f (-x)=f x):
    ∃ C≥0,∀ x∈Icc (0:ℝ) 1,|f x-f 0|≤C*x^2:=by
  have H0:HasDerivAt f (deriv f 0) ((fun x:ℝ=>-x) 0):=by simpa using (hf 0).differentiableAt.hasDerivAt
  have HC0:=H0.comp 0 ((hasDerivAt_id (0:ℝ)).neg)
  have E:f ∘ (fun x:ℝ=>-x)=f:=funext he
  change HasDerivAt (f ∘ (fun x:ℝ=>-x)) _ 0 at HC0
  rw [E] at HC0
  have hd0:deriv f 0=0:=by have H:=HC0.deriv;linarith
  have HC:ContDiff ℝ 2 f:=contDiff_iff_contDiffAt.mpr (fun x=>(hf x).contDiffAt)
  have HD:ContDiff ℝ 1 (deriv f):=HC.deriv'
  obtain ⟨C,hC,HB⟩:=GreenSmoothSymbol.compact_bound _ HD.continuous_deriv_one.continuousOn
  have Hs(s:ℝ)(hs:0≤s)(hs1:s≤1):|deriv f s|≤C*s:=by
    have H:‖deriv f s-deriv f 0‖≤C*‖s-0‖:=(convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _=>HD.differentiable (by norm_num) x)
      (fun x hx=>by simpa [Real.norm_eq_abs] using HB x ⟨hx.1,by linarith [hx.2]⟩)
      (by norm_num) ⟨hs,hs1⟩
    simpa [hd0,Real.norm_eq_abs,abs_of_nonneg hs] using H
  refine ⟨C,hC,?_⟩
  intro s hs
  have H:‖f s-f 0‖≤(C*s)*‖s-0‖:=(convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_deriv_le
      (fun x _=>(hf x).differentiableAt)
      (fun x hx=>by rw [Real.norm_eq_abs];exact (Hs x hx.1 (hx.2.trans hs.2)).trans (mul_le_mul_of_nonneg_left hx.2 hC))
      ⟨by norm_num,hs.1⟩ ⟨hs.1,le_rfl⟩
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] at H
  exact H.trans_eq (by ring)

theorem logS_quad:∃ C≥0,∀ a∈Icc (0:ℝ) 1,|Real.log (S a)-Real.log (S 0)|≤C*a^2:=
  even_analytic_quad _ (fun a=>(S_analytic a).log (S_pos a)) logS_even

#print axioms S_zero
#print axioms S_eq
#print axioms S_pos
#print axioms S_analytic
#print axioms logS_even
#print axioms even_analytic_quad
#print axioms logS_quad
end Hilbert18AmplitudeScalarQuad
