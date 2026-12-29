import HilbertGapKernelBounds
import HilbertMellinNormalizedReal
open Set Filter MeasureTheory Asymptotics Complex
open scoped Topology
namespace HilbertGapMellinAnalytic
open HilbertGapKernel HilbertGapKernelBounds HilbertMellinNormalizedReal
set_option maxHeartbeats 1500000

noncomputable def GM (s:ℂ):ℂ:=mellin (fun t=>(D t:ℂ)) (s+1)

theorem D_bigO_zero : (fun t:ℝ=>(D t:ℂ)) =O[𝓝[>] 0] (fun t:ℝ=>t^(-(-1:ℝ))):=by
  apply IsBigO.of_bound 7
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  rw [neg_neg,Real.rpow_one,Complex.norm_real,Real.norm_of_nonneg (D_nonneg t ht.le),Real.norm_of_nonneg ht.le]
  exact D_le_near t ht.le

theorem D_bigO_top : (fun t:ℝ=>(D t:ℂ)) =O[atTop] (fun t:ℝ=>Real.exp (-(1:ℝ)*t)):=by
  apply IsBigO.of_bound 4
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [Complex.norm_real,Real.norm_of_nonneg (D_nonneg t ht),Real.norm_of_nonneg (Real.exp_nonneg _),neg_one_mul]
  exact D_le_top t ht

theorem Dc_local : LocallyIntegrableOn (fun t:ℝ=>(D t:ℂ)) (Ioi 0):=by
  have H:IntegrableOn (fun t:ℝ=>(D t:ℂ)) (Ioi 0):=D_integrable.ofReal
  exact H.locallyIntegrableOn

theorem GM_diff (s:ℂ) (hs:-2<s.re):DifferentiableAt ℂ GM s:=by
  have H:DifferentiableAt ℂ (mellin (fun t=>(D t:ℂ))) (s+1):=by
    exact mellin_differentiableAt_of_isBigO_rpow_exp (by norm_num:0<(1:ℝ)) Dc_local D_bigO_top D_bigO_zero (by simp;linarith)
  exact H.comp s (differentiableAt_id.add_const 1)

theorem GM_real (s:ℝ):GM (s:ℂ)=((∫ t in Ioi (0:ℝ),t^s*D t:ℝ):ℂ):=by
  unfold GM
  rw [← ofReal_one,← ofReal_add,mellin_real]
  simp

theorem GM_derivative_zero :HasDerivAt GM
    ((∫ t in Ioi (0:ℝ),Real.log t*D t:ℝ):ℂ) 0:=by
  have Htop:=D_bigO_top.trans (isLittleO_exp_neg_mul_rpow_atTop (by norm_num:0<(1:ℝ)) (-(2:ℝ))).isBigO
  have H:= (mellin_hasDerivAt_of_isBigO_rpow (s:=(1:ℂ)) Dc_local Htop (by norm_num) D_bigO_zero (by norm_num)).2
  have H1:HasDerivAt (fun s:ℂ=>s+1) 1 0:=by simpa [id] using (hasDerivAt_id (0:ℂ)).add_const 1
  have H2:HasDerivAt (mellin (fun t:ℝ=>(D t:ℂ))) (mellin (fun t:ℝ=>Real.log t • (D t:ℂ)) 1) ((fun s:ℂ=>s+1) 0):=by simpa using H
  have H3:=H2.comp 0 H1
  have E:(fun t:ℝ=>Real.log t • (D t:ℂ))=(fun t:ℝ=>((Real.log t*D t:ℝ):ℂ)):=by
    funext t
    simp [Complex.real_smul]
  rw [E,← ofReal_one,mellin_real] at H3
  simpa [GM,Function.comp_def] using H3

theorem D_weight_integrable (s:ℝ) (hs:0<s):IntegrableOn (fun t:ℝ=>t^s*D t) (Ioi 0):=by
  have H:=mellinConvergent_of_isBigO_rpow_exp (by norm_num:0<(1:ℝ)) Dc_local D_bigO_top D_bigO_zero (s:=((s:ℂ)+1)) (by simp;linarith)
  unfold MellinConvergent at H
  have E:(fun t:ℝ=>(t:ℂ)^((s:ℂ)+1-1) • (D t:ℂ))=ᵐ[volume.restrict (Ioi 0)](fun t:ℝ=>((t^s*D t:ℝ):ℂ)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [add_sub_cancel_right,← Complex.ofReal_cpow ht.le,smul_eq_mul,← Complex.ofReal_mul]
  have HH:IntegrableOn (fun t:ℝ=>((t^s*D t:ℝ):ℂ)) (Ioi 0):=H.congr E
  simpa using HH.re

#print axioms D_bigO_zero
#print axioms D_bigO_top
#print axioms GM_diff
#print axioms GM_real
#print axioms GM_derivative_zero
#print axioms D_weight_integrable
end HilbertGapMellinAnalytic
