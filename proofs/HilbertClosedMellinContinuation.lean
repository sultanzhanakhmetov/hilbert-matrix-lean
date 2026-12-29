import HilbertClosedMellinZetaIdentity
open Complex Set Filter
open scoped Topology
namespace HilbertClosedMellinContinuation
open HilbertClosedMellinZetaIdentity HilbertZetaPoleCleared HilbertClosedConstantMellinAnalytic HilbertMellinRegularizedDerivative
set_option maxHeartbeats 1600000

noncomputable def P (z:ℂ):ℂ:=(z-1)*(z-2)
noncomputable def CW (q:ℝ) (z:ℂ):ℂ:=
    (z-1)*cleared (q:UnitAddCircle) (z-1)-(q:ℂ)*(z-2)*cleared (q:UnitAddCircle) z
noncomputable def CE (z:ℂ):ℂ:=
    3/2*CW 1 z+1/2*(z-2)*cleared ((1:ℝ):UnitAddCircle) z-1/2*P z
    -4*(2:ℂ)^(-z)*(CW (1/4) z+CW (3/4) z)+2*(2:ℂ)^(-z)*CW 1 z

theorem CW_eq (q:ℝ) (z:ℂ) (h1:z≠1) (h2:z≠2):
    CW q z=P z*wp q z:=by
  have H:z-1≠1:=by intro h;apply h2;linear_combination h
  unfold CW P wp hq
  rw [cleared_eq _ H,cleared_eq _ h1]
  ring

theorem CE_eq (z:ℂ) (h1:z≠1) (h2:z≠2):
    CE z=P z*Expr z:=by
  unfold CE Expr
  simp_rw [CW_eq _ z h1 h2,cleared_eq _ h1]
  unfold P hq
  ring

theorem P_diff : Differentiable ℂ P:=by unfold P;fun_prop

theorem CW_diff (q:ℝ):Differentiable ℂ (CW q):=by
  unfold CW
  have H1:Differentiable ℂ (fun z=>cleared (q:UnitAddCircle) (z-1)):=
    (cleared_diff _).comp (differentiable_id.sub_const 1)
  have H2:Differentiable ℂ (fun z=>cleared (q:UnitAddCircle) z):=cleared_diff _
  fun_prop

theorem CE_diff : Differentiable ℂ CE:=by
  unfold CE
  have H1:=CW_diff 1
  have H2:=CW_diff (1/4)
  have H3:=CW_diff (3/4)
  have H4:=cleared_diff ((1:ℝ):UnitAddCircle)
  have H5:=P_diff
  have H6:Differentiable ℂ (fun z:ℂ=>(2:ℂ)^(-z)):=(differentiable_const_cpow_of_neZero _).comp differentiable_id.neg
  fun_prop

theorem M_diff (z:ℂ) (hz:-1<z.re):DifferentiableAt ℂ M z:=by
  have H:∀ n:ℕ,z+1≠-n:=by
    intro n H
    have :=congrArg Complex.re H
    simp at this
    linarith [show 0≤(n:ℝ) by positivity]
  unfold M normalized
  exact ((differentiableAt_id.mul (R_mellin_diff z hz)).add_const _).div
    ((Complex.differentiableAt_Gamma _ H).comp z (differentiableAt_id.add_const 1)) (Complex.Gamma_ne_zero H)

theorem cleared_identity (z:ℂ) (hz:-1<z.re):P z*M z=CE z:=by
  let U:Set ℂ:={s|-1<s.re}
  have hU:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  have hconv:Convex ℝ U:=convex_halfSpace_re_gt (-1)
  have hL:AnalyticOnNhd ℂ (fun z=>P z*M z) U:=by
    apply (Complex.analyticOnNhd_iff_differentiableOn hU).mpr
    intro s hs
    exact ((P_diff s).mul (M_diff s hs)).differentiableWithinAt
  have hR:AnalyticOnNhd ℂ CE U:=fun w _=>CE_diff.analyticAt w
  have h3:(3:ℂ)∈U:=by norm_num [U]
  have hE:∃ᶠ z in 𝓝[≠] (3:ℂ),P z*M z=CE z:=by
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
      rw [M_real (y n) (hy n),CE_eq _ h1 h2]
  exact hL.eqOn_of_preconnected_of_frequently_eq hR hconv.isPreconnected h3 hE hz

theorem M_eq_expr (z:ℂ) (hz:-1<z.re) (h1:z≠1) (h2:z≠2):M z=Expr z:=by
  have H:=cleared_identity z hz
  rw [CE_eq z h1 h2] at H
  exact mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)) H

#print axioms CW_eq
#print axioms CE_eq
#print axioms P_diff
#print axioms CW_diff
#print axioms CE_diff
#print axioms M_diff
#print axioms cleared_identity
#print axioms M_eq_expr
end HilbertClosedMellinContinuation
