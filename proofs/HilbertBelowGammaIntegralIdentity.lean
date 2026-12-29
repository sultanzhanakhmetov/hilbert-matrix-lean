import HilbertBelowGammaSeries
open Set Filter MeasureTheory Finset
open scoped Topology
namespace HilbertBelowGammaIntegralIdentity
open HilbertBelowLogGammaKernel HilbertBelowGammaDominated HilbertBelowGammaSeries
set_option maxHeartbeats 1500000

theorem partial_eq (q t:ℝ) (ht:0<t) (N:ℕ):
    (∑ n∈range (N+1),fu q t*Real.exp (-(n:ℝ)*t))=
      fu q t/(1-Real.exp (-t))*(1-Real.exp (-(N+1:ℝ)*t)):=by
  have hq:Real.exp (-t)<1:=Real.exp_lt_one_iff.mpr (by linarith)
  simp_rw [show ∀ n:ℕ,Real.exp (-(n:ℝ)*t)=Real.exp (-t)^n by intro n;rw [← Real.exp_nat_mul];congr 1;ring]
  rw [← Finset.mul_sum,geom_sum_eq hq.ne]
  have H:Real.exp (-t)^(N+1)=Real.exp (-(N+1:ℝ)*t):=by rw [← Real.exp_nat_mul];push_cast;congr 1;ring
  rw [H]
  field_simp [show Real.exp (-t)-1≠0 by linarith,show 1-Real.exp (-t)≠0 by linarith]
  <;> ring

theorem gamma_kernel_integral (q:ℝ) (hq:0<q):
    (∫ t in Ioi (0:ℝ),fu q t/(1-Real.exp (-t)))=
      -Real.log (Real.Gamma q)-(q-1)*Real.eulerMascheroniConstant:=by
  let F:=fun N:ℕ=>fun t:ℝ=>fu q t/(1-Real.exp (-t))*(1-Real.exp (-(N+1:ℝ)*t))
  have HI:=fu_over_integrable q hq
  have HM (N:ℕ):AEStronglyMeasurable (F N) (volume.restrict (Ioi 0)):=by
    unfold F fu TraceGammaIntegral.frullani
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  have HB (N:ℕ):∀ᵐ t∂volume.restrict (Ioi 0),‖F N t‖≤|fu q t/(1-Real.exp (-t))|:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:0<t:=ht
    have E:0≤1-Real.exp (-(N+1:ℝ)*t):=sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [show 0≤(N:ℝ) by positivity]))
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg E]
    apply mul_le_of_le_one_right (abs_nonneg _)
    linarith [Real.exp_nonneg (-(N+1:ℝ)*t)]
  have HL:∀ᵐ t∂volume.restrict (Ioi 0),Tendsto (fun n:ℕ=>F n t) atTop (𝓝 (fu q t/(1-Real.exp (-t)))):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp:0<t:=ht
    have H:Tendsto (fun n:ℕ=>-(n+1:ℝ)*t) atTop atBot:=by
      have P:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
      have P':Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop_add_const_right atTop 1 P
      convert P'.const_mul_atTop_of_neg (neg_neg_of_pos hp) using 1
      funext n;ring
    have HH:= (Real.tendsto_exp_atBot.comp H).const_sub 1
    simpa [F] using HH.const_mul (fu q t/(1-Real.exp (-t)))
  have H:=tendsto_integral_of_dominated_convergence (fun t=>|fu q t/(1-Real.exp (-t))|) HM HI.abs HB HL
  have E (N:ℕ):(∫ t in Ioi (0:ℝ),F N t)=∑ n∈range (N+1),term q n:=by
    have HE:F N=ᵐ[volume.restrict (Ioi 0)] fun t=>∑ n∈range (N+1),fu q t*Real.exp (-(n:ℝ)*t):=by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (partial_eq q t ht N).symm
    rw [integral_congr_ae HE,integral_finset_sum _ (fun n _=>fu_scaled_integrable q hq n)]
    simp_rw [fu_scaled_integral q hq]
    rfl
  simp_rw [E] at H
  exact tendsto_nhds_unique H (term_limit q hq)

#print axioms partial_eq
#print axioms gamma_kernel_integral
end HilbertBelowGammaIntegralIdentity
