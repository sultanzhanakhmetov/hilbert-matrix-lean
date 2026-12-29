import HilbertCriticalCoercivity
import HilbertActualInverseWeight
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalInverseWeight
open HilbertActualInverseWeight HilbertActualTailOperator HilbertTailFinal HilbertLogCellPartition HilbertTailCompression HilbertTailInverseWeight HilbertReciprocalCoercivity HilbertWeightConjugation HilbertUnclippedWeight HilbertActualWaveError GreenTraceShift GreenSmoothFunctional HilbertCriticalCoercivity HilbertUnclippedWeight HilbertBoundedDiagonal HilbertLogCommutatorOperator HilbertLogCommutatorCheb ChebyshevCommutator CoerciveCompression
set_option maxHeartbeats 1500000
theorem uniform_tail_comm_crit (α : ℝ)  (hα : 1/2≤α) :
    ∃ C>0,∀ n (hN : 1≤anchor α n) L (hL : 1≤L),
      let w:=fun j:ℕ=>1+t (anchor α n) j
      let hw:∀ j,1≤w j := fun j=>by dsimp [w];linarith [node_nonneg (anchor α n) (by linarith) j]
      ‖truncWeight w hw L hL*Ktail 0 α hα n-Ktail 0 α hα n*truncWeight w hw L hL‖≤C := by
  obtain ⟨M,hM,HM⟩:=diag_comm_norm_uniform α hα
  let S:=∑' j,|GreenSmoothFunctional.a (m 0) j| *((j:ℝ)+1)^2
  have hS : 0≤S := tsum_nonneg (fun _=>by positivity)
  refine ⟨1+M*S,by positivity,?_⟩
  intro n hN L hL
  dsimp only
  rw [tail_comm 0 α hα n hN L hL]
  refine (tail_norm n _).trans ?_
  let D:=P α (Real.log (anchor α n)) (L-1) (by linarith)
  have E : (1+D)*full 0 α hα-full 0 α hα*(1+D)=d D (smoothOp α hα (m 0)) := by
    rw [full_smooth_crit α hα];unfold d;noncomm_ring
  rw [E]
  have Hd : d D (GreenChebyshev.X α hα)=(1/2:ℝ) • (D*greenOp α hα-greenOp α hα*D) := by
    unfold d GreenChebyshev.X
    apply ContinuousLinearMap.ext
    intro z
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,map_sub,map_smul]
    module
  have HB : ‖d D (GreenChebyshev.X α hα)‖≤M := by
    rw [Hd,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
    have HH := HM (tlog α (Real.log (anchor α n)) (L-1)) (L-1) (by linarith)
      (tlog_bound α _ _ (by linarith)) (tlog_lipschitz α _ _)
    change ‖D*greenOp α hα-greenOp α hα*D‖≤M at HH
    linarith
  exact (d_smooth_bound α hα D M hM.le HB (m 0) (m_smooth_crit)).trans (by dsimp [S];linarith)


theorem actual_weighted_inverse_crit (α : ℝ)  (hα : 1/2≤α) :
    ∃ M>0,∀ n (hN : 1≤anchor α n),
      let w:=fun j:ℕ=>1+t (anchor α n) j
      let hw:∀ j,1≤w j := fun j=>by dsimp [w];linarith [node_nonneg (anchor α n) (by linarith) j]
      IsUnit (Ktail 0 α hα n) ∧
      ∃ B : HilbertSchurTest.Seq→L[ℝ] HilbertSchurTest.Seq, ‖B‖≤M ∧
        ∀ x i,B x i=w i*Ring.inverse (Ktail 0 α hα n) (inverseWeight w hw x) i := by
  obtain ⟨c,hc,hc1,Htail,Hhalf⟩:=common_coercivity_crit α hα
  obtain ⟨C,hC,H⟩:=uniform_tail_comm_crit α hα
  refine ⟨c⁻¹+(c⁻¹)^2*C,by positivity,?_⟩
  intro n hN
  dsimp only
  have HK := coercive_unit _ c hc (Htail n)
  exact ⟨HK,weighted_inverse_generic _ _ _ c⁻¹ C (by positivity) hC.le HK
    (inverse_bound _ c hc (Htail n)) (H n hN)⟩

#print axioms uniform_tail_comm_crit
#print axioms actual_weighted_inverse_crit
end HilbertCriticalInverseWeight
