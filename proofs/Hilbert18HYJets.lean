import Hilbert18SymbolJets
import Hilbert18JetAlgebra
open Set
namespace Hilbert18HYJets
open ReferenceSymbolAnalytic Hilbert18JetAlgebra Hilbert18SymbolJets

theorem D_UB (A B : ℝ) (hA : 0≤A) (hB : 0≤B) : UB (Icc 0 A) (Icc 0 B) D := by
  refine ⟨fun a ha x hx m=>(D_analytic a x).contDiffAt,?_⟩
  intro m
  obtain ⟨M,hM,HM⟩:=D_deriv_uniform_compact A B hA hB m
  refine ⟨M,hM,?_⟩
  intro a ha x hx
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  exact HM a ha x hx

theorem HY_UB (A B : ℝ) (hA : 0≤A) (hB : 0<B) : UB (Icc 0 A) (Icc 0 B) HY := by
  let f := fun y:ℝ=>(y+1/4)/C y
  have Hf : UB (Icc 0 A) (Icc 0 B) (fun _=>f) := by
    apply UB.of_fixed (uniqueDiffOn_Icc hB) isCompact_Icc
    intro x hx m
    exact (((analyticAt_id.add analyticAt_const).div (C_analytic x) (C_pos x hx.1).ne') : AnalyticAt ℝ f x).contDiffAt
  have H := Hf.mul (uniqueDiffOn_Icc hB) (D_UB A B hA hB.le)
  have E : HY = fun a y=>f y*D a y := by funext a y; unfold HY f; ring
  rw [E]
  exact H

#print axioms D_UB
#print axioms HY_UB
end Hilbert18HYJets
