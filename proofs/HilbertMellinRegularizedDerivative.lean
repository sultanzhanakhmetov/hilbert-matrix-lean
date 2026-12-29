import Mathlib
open Complex Set Filter MeasureTheory
open scoped Topology
namespace HilbertMellinRegularizedDerivative
set_option maxHeartbeats 1200000

noncomputable def normalized (f:ℝ→ℂ) (c:ℂ) (s:ℂ):ℂ:=
  (s*mellin f s+c)/Gamma (s+1)

theorem derivative_zero (f:ℝ→ℂ) (c:ℂ) (hf:DifferentiableAt ℂ (mellin f) 0):
    HasDerivAt (normalized f c) (mellin f 0+c*(Real.eulerMascheroniConstant:ℂ)) 0:=by
  have H1:HasDerivAt (fun s:ℂ=>s*mellin f s+c) (mellin f 0) 0:=by
    simpa [id] using (((hasDerivAt_id (0:ℂ)).mul hf.hasDerivAt).add_const c)
  have H2:HasDerivAt (fun s:ℂ=>Gamma (s+1)) (-(Real.eulerMascheroniConstant:ℂ)) 0:=by
    have H : HasDerivAt (fun s:ℂ=>s+1) 1 0:=by simpa [id] using (hasDerivAt_id (0:ℂ)).add_const 1
    have HG : HasDerivAt Gamma (-(Real.eulerMascheroniConstant:ℂ)) ((fun s:ℂ=>s+1) 0):=by simpa using Complex.hasDerivAt_Gamma_one
    simpa [Function.comp_def] using HG.comp 0 H
  convert H1.div H2 (by simp [Gamma_one]) using 1
  simp [Gamma_one]

theorem derivative_real (f:ℝ→ℝ) (c:ℝ) (hf:DifferentiableAt ℂ (mellin (fun t=> (f t:ℂ))) 0):
    HasDerivAt (normalized (fun t=>(f t:ℂ)) c)
      (((∫ t in Ioi (0:ℝ),f t/t)+c*Real.eulerMascheroniConstant:ℝ):ℂ) 0:=by
  have E:mellin (fun t=>(f t:ℂ)) 0=((∫ t in Ioi (0:ℝ),f t/t:ℝ):ℂ):=by
    unfold mellin
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [sub_eq_add_neg,cpow_neg_one,smul_eq_mul,div_eq_mul_inv,mul_comm]
  convert derivative_zero (fun t=>(f t:ℂ)) c hf using 1
  rw [E]
  push_cast
  ring

#print axioms derivative_zero
#print axioms derivative_real
end HilbertMellinRegularizedDerivative
