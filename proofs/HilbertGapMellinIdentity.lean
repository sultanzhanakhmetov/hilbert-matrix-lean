import HilbertGapIntegrationByParts
import HilbertHurwitzDuplication
import HilbertClosedMellinContinuation
open Complex Set Filter MeasureTheory
open scoped Topology
namespace HilbertGapMellinIdentity
open HilbertGapMellinTerms HilbertGapMellinAnalytic HilbertGapIntegrationByParts HilbertClosedConstantMellinTerms HilbertHurwitzDuplication HilbertZetaPoleCleared HilbertClosedMellinContinuation
set_option maxHeartbeats 1600000

noncomputable def gE (z:ℂ):ℂ:=
  Gamma (z+1)*((1-3*(2:ℂ)^(-z)-4*(4:ℂ)^(-z))*riemannZeta (z-1)+(4:ℂ)^(-z)*(HZ ((1/4:ℝ):UnitAddCircle) z-HZ ((3/4:ℝ):UnitAddCircle) z))

theorem GM_real_eq (s:ℝ) (hs:2<s):GM (s:ℂ)=gE s:=by
  rw [GM_real,ibp s hs,B_eval s hs]
  have HS (q:ℝ) (hq:0<q) (hq1:q≤1):(S q s:ℂ)=HZ (q:UnitAddCircle) s:=rS_eq q s hq hq1 (by linarith)
  have HS1:(S 1 (s-1):ℂ)=riemannZeta ((s:ℂ)-1):=by
    simpa [param_one] using rS_eq 1 (s-1) (by norm_num) (by norm_num) (by linarith)
  unfold gE
  rw [Gamma_add_one _ (by exact_mod_cast (show s≠0 by linarith)),Gamma_ofReal]
  push_cast
  rw [HS1,HS _ (by norm_num) (by norm_num),HS _ (by norm_num) (by norm_num),
    Complex.ofReal_cpow (by norm_num:0≤(2:ℝ)),Complex.ofReal_cpow (by norm_num:0≤(4:ℝ))]
  norm_num
  ring

noncomputable def gEC (z:ℂ):ℂ:=
  Gamma (z+1)*((1-3*(2:ℂ)^(-z)-4*(4:ℂ)^(-z))*(z-1)*cleared ((1:ℝ):UnitAddCircle) (z-1)
  +(4:ℂ)^(-z)*(z-2)*(cleared ((1/4:ℝ):UnitAddCircle) z-cleared ((3/4:ℝ):UnitAddCircle) z))

theorem gEC_eq (z:ℂ) (h1:z≠1) (h2:z≠2):gEC z=P z*gE z:=by
  have h:z-1≠1:=by intro H;apply h2;linear_combination H
  unfold gEC gE P
  rw [cleared_eq _ h,cleared_eq _ h1,cleared_eq _ h1,param_one]
  ring

theorem gEC_diff (z:ℂ) (hz:-1<z.re):DifferentiableAt ℂ gEC z:=by
  have H:∀ n:ℕ,z+1≠-n:=by
    intro n H
    have :=congrArg Complex.re H
    simp at this
    linarith [show 0≤(n:ℝ) by positivity]
  have HG:DifferentiableAt ℂ (fun z=>Gamma (z+1)) z:=
    (Complex.differentiableAt_Gamma _ H).comp z (differentiableAt_id.add_const 1)
  have HC1:DifferentiableAt ℂ (fun z=>cleared ((1:ℝ):UnitAddCircle) (z-1)) z:=
    ((cleared_diff _) (z-1)).comp z (differentiableAt_id.sub_const 1)
  have HC2:=cleared_diff ((1/4:ℝ):UnitAddCircle) z
  have HC3:=cleared_diff ((3/4:ℝ):UnitAddCircle) z
  have H2:DifferentiableAt ℂ (fun z:ℂ=>(2:ℂ)^(-z)) z:=(differentiableAt_id.neg).const_cpow (Or.inl (by norm_num))
  have H4:DifferentiableAt ℂ (fun z:ℂ=>(4:ℂ)^(-z)) z:=(differentiableAt_id.neg).const_cpow (Or.inl (by norm_num))
  unfold gEC
  fun_prop

theorem cleared_GM (z:ℂ) (hz:-1<z.re):P z*GM z=gEC z:=by
  let U:Set ℂ:={s|-1<s.re}
  have hU:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  have hconv:Convex ℝ U:=convex_halfSpace_re_gt (-1)
  have hL:AnalyticOnNhd ℂ (fun z=>P z*GM z) U:=by
    apply (Complex.analyticOnNhd_iff_differentiableOn hU).mpr
    intro s hs
    exact ((P_diff s).mul (GM_diff s (by change -1<s.re at hs;linarith))).differentiableWithinAt
  have hR:AnalyticOnNhd ℂ gEC U:=by
    apply (Complex.analyticOnNhd_iff_differentiableOn hU).mpr
    intro s hs
    exact (gEC_diff s hs).differentiableWithinAt
  have h3:(3:ℂ)∈U:=by norm_num [U]
  have hE:∃ᶠ z in 𝓝[≠] (3:ℂ),P z*GM z=gEC z:=by
    rw [frequently_iff_seq_forall]
    let y:=fun n:ℕ=>(3:ℝ)+1/(n+2)
    have hy (n:ℕ):2<y n:=by
      dsimp [y]
      have H:0<(1:ℝ)/(n+2):=by positivity
      linarith only [H]
    refine ⟨fun n=>(y n:ℂ),?_,fun n=>?_⟩
    · rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [← ofReal_ofNat,tendsto_ofReal_iff]
        have H:=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
        simpa [y,one_div] using H.const_add (3:ℝ)
      · exact Eventually.of_forall (fun n=>by
          simp only [mem_compl_iff,mem_singleton_iff,y]
          intro h
          have H:=congrArg Complex.re h
          change 3+1/((n:ℝ)+2)=3 at H
          have H':0<(1:ℝ)/(n+2):=by positivity
          linarith only [H,H'])
    · have h1:(y n:ℂ)≠1:=by exact_mod_cast (show y n≠1 by linarith [hy n])
      have h2:(y n:ℂ)≠2:=by exact_mod_cast (ne_of_gt (hy n))
      rw [GM_real_eq (y n) (hy n),gEC_eq _ h1 h2]
  exact hL.eqOn_of_preconnected_of_frequently_eq hR hconv.isPreconnected h3 hE hz

theorem GM_eq (z:ℂ) (hz:-1<z.re) (h1:z≠1) (h2:z≠2):GM z=gE z:=by
  have H:=cleared_GM z hz
  rw [gEC_eq z h1 h2] at H
  exact mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)) H

#print axioms GM_real_eq
#print axioms gEC_eq
#print axioms gEC_diff
#print axioms cleared_GM
#print axioms GM_eq
end HilbertGapMellinIdentity
