import HilbertHurwitzMellinIdentity
open Complex Set Filter
open scoped Topology
namespace HilbertHurwitzDerivative
open HilbertHurwitzMellinIdentity HilbertHurwitzMellinAnalytic HilbertMellinRegularizedDerivative HilbertHurwitzKernel
set_option maxHeartbeats 1500000

theorem normalized_eq_diff (q:ℝ) (hq:0<q) (hq1:q≤1) {z:ℂ} (hz':-1<z.re):
    normalized (fun t=>(R q t:ℂ)) (1-(q:ℂ)) z=diff q z:=by
  let U:Set ℂ:={s|-1<s.re}
  have hU:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  have hconv:Convex ℝ U:=convex_halfSpace_re_gt (-1)
  have hA:AnalyticOnNhd ℂ (normalized (fun t=>(R q t:ℂ)) (1-(q:ℂ))) U:=by
    apply (Complex.analyticOnNhd_iff_differentiableOn hU).mpr
    intro s hs
    have hsp:-1<s.re:=hs
    have H:∀ n:ℕ,s+1≠-n:=by
      intro n H
      have := congrArg Complex.re H
      simp at this
      linarith [show 0≤(n:ℝ) by positivity]
    have HΓ:DifferentiableAt ℂ Gamma (s+1):=Complex.differentiableAt_Gamma _ H
    have hΓ:Gamma (s+1)≠0:=Complex.Gamma_ne_zero H
    apply DifferentiableAt.differentiableWithinAt
    unfold normalized
    exact ((differentiableAt_id.mul (R_mellin_diff q hq s hsp)).add_const _).div
      (HΓ.comp s ((differentiableAt_id).add_const 1)) hΓ
  have hB:AnalyticOnNhd ℂ (diff q) U:=by
    apply (Complex.analyticOnNhd_iff_differentiableOn hU).mpr
    exact (HurwitzZeta.differentiable_hurwitzZeta_sub_hurwitzZeta (q:UnitAddCircle) (1:ℝ)).differentiableOn
  have h2:(2:ℂ)∈U:=by norm_num [U]
  have hE: ∃ᶠ s:ℂ in 𝓝[≠] (2:ℂ), normalized (fun t=>(R q t:ℂ)) (1-(q:ℂ)) s=diff q s :=by
    rw [frequently_iff_seq_forall]
    let y:=fun n:ℕ=>(2:ℝ)+1/(n+2)
    have hy (n:ℕ):1<y n:=by
      dsimp [y]
      have H:0<(1:ℝ)/(n+2):=by positivity
      linarith only [H]
    refine ⟨fun n=>(y n:ℂ),?_,fun n=>normalized_diff q (y n) hq hq1 (hy n)⟩
    rw [tendsto_nhdsWithin_iff]
    constructor
    · rw [← ofReal_ofNat,tendsto_ofReal_iff]
      have H:=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
      simpa [y,one_div] using H.const_add (2:ℝ)
    · exact Eventually.of_forall (fun n=>by
        simp only [mem_compl_iff,mem_singleton_iff,y]
        intro h
        have H:=congrArg Complex.re h
        change 2+1/((n:ℝ)+2)=2 at H
        have H':0<(1:ℝ)/(n+2):=by positivity
        linarith only [H,H'])
  exact hA.eqOn_of_preconnected_of_frequently_eq hB hconv.isPreconnected h2 hE hz'

theorem hurwitz_diff_derivative (q:ℝ) (hq:0<q) (hq1:q≤1):
    HasDerivAt (diff q) (Real.log (Real.Gamma q):ℂ) 0:=by
  apply (normalized_deriv q hq).congr_of_eventuallyEq
  filter_upwards [isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds (by norm_num: (0:ℂ)∈{s:ℂ|-1<s.re})] with z hz'
  exact (normalized_eq_diff q hq hq1 hz').symm

#print axioms normalized_eq_diff
#print axioms hurwitz_diff_derivative

end HilbertHurwitzDerivative
