import HilbertGapMellinIdentity
open Complex Set Filter MeasureTheory
open scoped Topology
namespace HilbertGapMellinExtension
open HilbertGapMellinIdentity HilbertGapMellinAnalytic HilbertHurwitzDuplication HilbertZetaPoleCleared HilbertClosedMellinContinuation
set_option maxHeartbeats 1800000

noncomputable def gEC2 (z:ℂ):ℂ:=
  Gamma (z+2)*((1-3*(2:ℂ)^(-z)-4*(4:ℂ)^(-z))*(z-1)*cleared ((1:ℝ):UnitAddCircle) (z-1)
  +(4:ℂ)^(-z)*(z-2)*(cleared ((1/4:ℝ):UnitAddCircle) z-cleared ((3/4:ℝ):UnitAddCircle) z))

theorem gEC2_eq (z:ℂ) (h1:z≠1) (h2:z≠2) (hm:z≠-1):gEC2 z=(z+1)*P z*gE z:=by
  have h:z-1≠1:=by intro H;apply h2;linear_combination H
  unfold gEC2 gE P
  rw [show z+2=z+1+1 by ring,Gamma_add_one _ (by intro h;apply hm;linear_combination h)]
  rw [cleared_eq _ h,cleared_eq _ h1,cleared_eq _ h1,param_one]
  ring

theorem gEC2_diff (z:ℂ) (hz:-2<z.re):DifferentiableAt ℂ gEC2 z:=by
  have H:∀ n:ℕ,z+2≠-n:=by
    intro n H
    have :=congrArg Complex.re H
    simp at this
    linarith [show 0≤(n:ℝ) by positivity]
  have HG:DifferentiableAt ℂ (fun z=>Gamma (z+2)) z:=
    (Complex.differentiableAt_Gamma _ H).comp z (differentiableAt_id.add_const 2)
  have HC1:DifferentiableAt ℂ (fun z=>cleared ((1:ℝ):UnitAddCircle) (z-1)) z:=
    ((cleared_diff _) (z-1)).comp z (differentiableAt_id.sub_const 1)
  have HC2:=cleared_diff ((1/4:ℝ):UnitAddCircle) z
  have HC3:=cleared_diff ((3/4:ℝ):UnitAddCircle) z
  have H2:DifferentiableAt ℂ (fun z:ℂ=>(2:ℂ)^(-z)) z:=(differentiableAt_id.neg).const_cpow (Or.inl (by norm_num))
  have H4:DifferentiableAt ℂ (fun z:ℂ=>(4:ℂ)^(-z)) z:=(differentiableAt_id.neg).const_cpow (Or.inl (by norm_num))
  unfold gEC2
  fun_prop

theorem cleared_GM2 (z:ℂ) (hz:-2<z.re):(z+1)*P z*GM z=gEC2 z:=by
  let U:Set ℂ:={s|-2<s.re}
  have hU:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  have hconv:Convex ℝ U:=convex_halfSpace_re_gt (-2)
  have hL:AnalyticOnNhd ℂ (fun z=>(z+1)*P z*GM z) U:=by
    apply (Complex.analyticOnNhd_iff_differentiableOn hU).mpr
    intro s hs
    exact (((differentiableAt_id.add_const 1).mul (P_diff s)).mul (GM_diff s hs)).differentiableWithinAt
  have hR:AnalyticOnNhd ℂ gEC2 U:=by
    apply (Complex.analyticOnNhd_iff_differentiableOn hU).mpr
    intro s hs
    exact (gEC2_diff s hs).differentiableWithinAt
  have h3:(3:ℂ)∈U:=by norm_num [U]
  have hE:∃ᶠ z in 𝓝[≠] (3:ℂ),(z+1)*P z*GM z=gEC2 z:=by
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
      rw [GM_real_eq (y n) (hy n),gEC2_eq _ h1 h2 (by exact_mod_cast (show y n≠-1 by linarith [hy n]))]
  exact hL.eqOn_of_preconnected_of_frequently_eq hR hconv.isPreconnected h3 hE hz

theorem GM_eq_extended (z:ℂ) (hz:-2<z.re) (h1:z≠1) (h2:z≠2) (hm:z≠-1):GM z=gE z:=by
  have H:=cleared_GM2 z hz
  rw [gEC2_eq z h1 h2 hm] at H
  exact mul_left_cancel₀ (mul_ne_zero (by intro h;apply hm;linear_combination h) (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2))) H

#print axioms gEC2_eq
#print axioms gEC2_diff
#print axioms cleared_GM2
#print axioms GM_eq_extended
end HilbertGapMellinExtension
