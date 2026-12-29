import Mathlib
open Complex Set Filter
open scoped Topology
namespace HilbertZetaPoleCleared
set_option maxHeartbeats 1200000

noncomputable def HZ (q:UnitAddCircle) (s:ℂ):ℂ:=HurwitzZeta.hurwitzZeta q s
noncomputable def cleared (q:UnitAddCircle) (s:ℂ):ℂ:=
  (s-1)*(HZ q s-1/(s-1)/Gammaℝ s)+(Gammaℝ s)⁻¹

theorem cleared_eq (q:UnitAddCircle) {s:ℂ} (hs:s≠1):cleared q s=(s-1)*HZ q s:=by
  unfold cleared
  have h:s-1≠0:=sub_ne_zero.mpr hs
  simp only [div_eq_mul_inv,one_mul,mul_sub,←mul_assoc,mul_inv_cancel₀ h,one_mul]
  ring

theorem cleared_diff (q:UnitAddCircle):Differentiable ℂ (cleared q):=by
  intro s
  by_cases hs:s=1
  · subst s
    unfold cleared HZ
    have H:=HurwitzZeta.differentiableAt_hurwitzZeta_sub_one_div q
    exact (((differentiableAt_id.sub_const (1:ℂ)).mul H).add differentiable_Gammaℝ_inv.differentiableAt)
  · have H: DifferentiableAt ℂ (fun s:ℂ=>(s-1)*HZ q s) s:=
      (differentiableAt_id.sub_const 1).mul (HurwitzZeta.differentiableAt_hurwitzZeta q hs)
    apply H.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact cleared_eq q hz

theorem hz_zero_parameter : HZ 0=riemannZeta:=HurwitzZeta.hurwitzZeta_zero

theorem param_one : HZ ((1:ℝ):UnitAddCircle)=riemannZeta:=by
  rw [show ((1:ℝ):UnitAddCircle)=0 by exact AddCircle.coe_period (p:=(1:ℝ))]
  exact hz_zero_parameter

#print axioms cleared_eq
#print axioms cleared_diff
#print axioms hz_zero_parameter
#print axioms param_one
end HilbertZetaPoleCleared
