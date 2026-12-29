import Hilbert18LaplacePhase
import HilbertBelowGammaIntegralIdentity
open Filter Set MeasureTheory Finset
open scoped Topology
namespace Hilbert18PhaseKernel
open Hilbert18LaplacePhase
set_option maxHeartbeats 1500000

noncomputable def kernel (a t:ℝ):ℝ:= -(Real.exp (-t)/(1+Real.exp (-t/2)))*Real.sin (a*t)/t

theorem kernel_eq (a t:ℝ) (ht:0<t) :
    kernel a t=(Real.exp (-(3/2:ℝ)*t)-Real.exp (-t))/(1-Real.exp (-t))*Real.sin (a*t)/t := by
  have H:Real.exp (-t/2)<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have E:Real.exp (-t)=Real.exp (-t/2)^2:=by rw [pow_two,← Real.exp_add];congr 1;ring
  have E1:Real.exp (-(3/2:ℝ)*t)=Real.exp (-t)*Real.exp (-t/2):=by rw [← Real.exp_add];congr 1;ring
  unfold kernel
  rw [E1,E]
  set v:=Real.exp (-t/2)
  have hv:0<v:=Real.exp_pos _
  have hden:1-v^2≠0:=by nlinarith
  field_simp [hden,show 1+v≠0 by positivity]
  <;> ring

theorem kernel_integrable (a:ℝ):IntegrableOn (kernel a) (Ioi 0) := by
  apply Integrable.mono' ((sin_div_integrable a 1 (by norm_num)).abs) ((by unfold kernel;fun_prop : Measurable (kernel a)).aestronglyMeasurable)
  filter_upwards with t
  unfold kernel
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_neg,abs_div,abs_of_pos (Real.exp_pos _),abs_of_pos (show 0<1+Real.exp (-t/2) by positivity),abs_div,abs_mul,abs_of_pos (Real.exp_pos _)]
  rw [neg_one_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-t/2)])) (abs_nonneg _)) (abs_nonneg _)

noncomputable def partialKernel (a:ℝ) (N:ℕ) (t:ℝ):ℝ :=
  kernel a t*(1-Real.exp (-(N+1:ℝ)*t))

theorem partial_integral (a:ℝ) (N:ℕ) :
    (∫ t in Ioi (0:ℝ),partialKernel a N t)=
      ∑ n∈range (N+1), (Real.arctan (a/(3/2+(n:ℝ)))-Real.arctan (a/(1+(n:ℝ)))) := by
  let f:=fun n:ℕ=>fun t:ℝ=>Real.exp (-(3/2+(n:ℝ))*t)*Real.sin (a*t)/t - Real.exp (-(1+(n:ℝ))*t)*Real.sin (a*t)/t
  have E(t:ℝ)(ht:0<t):partialKernel a N t=∑ n∈range (N+1),f n t:=by
    unfold partialKernel
    rw [kernel_eq a t ht]
    have H(n:ℕ): f n t=(Real.exp (-(3/2:ℝ)*t)-Real.exp (-t))*Real.sin (a*t)/t*(Real.exp (-t))^n:=by
      dsimp [f]
      rw [← Real.exp_nat_mul,show -(3/2+(n:ℝ))*t=-(3/2:ℝ)*t+(n:ℝ)*(-t) by ring,show -(1+(n:ℝ))*t=-t+(n:ℝ)*(-t) by ring,Real.exp_add,Real.exp_add]
      ring
    simp_rw [H,← Finset.mul_sum,geom_sum_eq (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).ne]
    rw [← Real.exp_nat_mul]
    push_cast
    have hq: Real.exp (-t)≠1:=(Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).ne
    field_simp [show 1-Real.exp (-t)≠0 by exact sub_ne_zero.mpr hq.symm,sub_ne_zero.mpr hq]
    <;> ring
  rw [integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht=>E t ht)),integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro n hn
    dsimp [f]
    rw [integral_sub (sin_div_integrable a _ (by positivity)) (sin_div_integrable a _ (by positivity)),sin_div_integral a _ (by positivity),sin_div_integral a _ (by positivity)]
  · intro n hn
    exact (sin_div_integrable a _ (by positivity)).sub (sin_div_integrable a _ (by positivity))

theorem partial_limit (a:ℝ) :
    Tendsto (fun N:ℕ=>∑ n∈range (N+1), (Real.arctan (a/(3/2+(n:ℝ)))-Real.arctan (a/(1+(n:ℝ))))) atTop
      (𝓝 (∫ t in Ioi (0:ℝ),kernel a t)) := by
  simp_rw [← partial_integral]
  apply tendsto_integral_of_dominated_convergence (fun t=>|kernel a t|) (fun N=>(by unfold partialKernel kernel;fun_prop : Measurable (partialKernel a N)).aestronglyMeasurable) (kernel_integrable a).abs
  · intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:0<t:=ht
    unfold partialKernel
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (show 0≤(N:ℝ) by positivity) hp.le] : -(N+1:ℝ)*t≤0)))]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [Real.exp_pos (-(N+1:ℝ)*t)])
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:0<t:=ht
    have H:Tendsto (fun n:ℕ=>-(n+1:ℝ)*t) atTop atBot:=by
      have P:=tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
      convert P.const_mul_atTop_of_neg (neg_neg_of_pos hp) using 1
      funext n;ring
    have HH:= (Real.tendsto_exp_atBot.comp H).const_sub 1
    simpa [partialKernel] using HH.const_mul (kernel a t)
#print axioms kernel_eq
#print axioms kernel_integrable
#print axioms partial_integral
#print axioms partial_limit
end Hilbert18PhaseKernel
