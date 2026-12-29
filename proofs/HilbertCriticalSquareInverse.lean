import HilbertCriticalInverseWeight
import HilbertLogCommutatorSquareCheb
import HilbertWeightedCutoff5
import HilbertSquareInverseAlgebra
import HilbertSquareUnclipped
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertCriticalSquareInverse
open HilbertActualTailOperator HilbertTailInverseWeight HilbertReciprocalCoercivity HilbertTailFinal HilbertTailCompression HilbertLogCellPartition HilbertUnclippedWeight HilbertBoundedDiagonal HilbertWeightConjugation HilbertLogCommutatorOperator HilbertLogCommutatorCheb GreenSmoothFunctional GreenTraceShift ChebyshevCommutator CoerciveCompression HilbertActualInverseWeight HilbertCriticalCoercivity HilbertCriticalWFlat HilbertWFlat HilbertLogCommutatorSquareCheb HilbertWeightedCutoff5 HilbertSquareInverseAlgebra HilbertSquareUnclipped
set_option maxHeartbeats 1500000
local instance : Nontrivial Seq := ⟨⟨GreenTraceShift.w 0,0,by
  intro H
  have HH := congrArg (fun x : Seq => x 0) H
  simpa [GreenTraceShift.w_apply] using HH⟩⟩

theorem m_smooth5_crit : ContDiffOn ℝ 5 (m 0) (Icc 0 4) := by
  have H : ContDiffOn ℝ 5 (fun u:ℝ=>1-C0 0*u+Wspec 0 u) (Icc 0 4) :=
    (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).add (fun u hu=>(Wspec_smoothAt_crit 5 u hu).contDiffWithinAt)
  apply H.congr
  intro u hu
  rcases eq_or_lt_of_le hu.1 with h|h
  · subst u
    simp [m,Wspec,ReferenceSymbolAnalytic.U_zero]
  · simp [m,Wspec,not_le_of_gt h]
theorem tail_comm_generic (F : Seq→L[ℝ] Seq) (α : ℝ) (n : ℕ) (hN : 1≤anchor α n) (L : ℝ) (hL : 1≤L) :
    let w:=fun j:ℕ=>1+t (anchor α n) j
    let hw:∀ j,1≤w j := fun j=>by dsimp [w];linarith [node_nonneg (anchor α n) (by linarith) j]
    let W:=truncWeight w hw L hL
    let V:=1+P α (Real.log (anchor α n)) (L-1) (by linarith)
    W*tail n F-tail n F*W=tail n (V*F-F*V) := by
  dsimp only
  apply matrix_ext
  intro i j
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,lp.coeFn_sub,Pi.sub_apply,tail_entry,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,lp.coeFn_sub,Pi.sub_apply]
  -- expand the two diagonal operators on the first term and basis vector
  unfold truncWeight
  rw [diagOp_apply,diag_single, map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [tail_entry]
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,lp.coeFn_add,Pi.add_apply]
  unfold P
  rw [diagOp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,diag_single,map_add,
    map_smul,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [← cut_value α n i hN L hL,← cut_value α n j hN L hL]
  ring

theorem uniform_tail_comm2_crit (α:ℝ) (hα:1/2≤α) :
    ∃ C>0,∀ n (hN:1≤anchor α n) L (hL:1≤L),
      let w:=fun j:ℕ=>1+t (anchor α n) j
      let hw:∀ j,1≤w j:=fun j=>by dsimp [w];linarith [node_nonneg (anchor α n) (by linarith) j]
      let W:=truncWeight w hw L hL
      ‖d W (Ktail 0 α hα n)‖≤C ∧ ‖d W (d W (Ktail 0 α hα n))‖≤C := by
  obtain ⟨M,hM,HM⟩:=diag_dX_bounds α hα
  let S2:=∑' j,|a (m 0) j| *((j:ℝ)+1)^2
  let S4:=∑' j,|a (m 0) j| *((j:ℝ)+1)^4
  have hS2:0≤S2:=tsum_nonneg (fun _=>by positivity)
  have hS4:0≤S4:=tsum_nonneg (fun _=>by positivity)
  let C:=1+M*S2+(4*M^2+3*M)*S4
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro n hN L hL
  dsimp only
  let w:=fun j:ℕ=>1+t (anchor α n) j
  let hw:∀ j,1≤w j:=fun j=>by dsimp [w];linarith [node_nonneg (anchor α n) (by linarith) j]
  let W:=truncWeight w hw L hL
  let D:=P α (Real.log (anchor α n)) (L-1) (by linarith)
  let Q:=smoothOp α hα (m 0)
  have HH:=HM (tlog α (Real.log (anchor α n)) (L-1)) (L-1) (by linarith) (tlog_bound α _ _ (by linarith)) (tlog_lipschitz α _ _)
  change ‖d D (GreenChebyshev.X α hα)‖≤M ∧ ‖d D (d D (GreenChebyshev.X α hα))‖≤M at HH
  have H1:=d_smooth_bound α hα D M hM.le HH.1 (m 0) m_smooth_crit
  have H2:=d2_smooth_bound α hα D M hM.le HH.1 HH.2 (m 0) (a_weighted5 _ m_smooth5_crit)
  have Hcomm (F:Seq→L[ℝ] Seq):d W (tail n F)=tail n (d D F) := by
    have H:=tail_comm_generic F α n hN L hL
    change d W (tail n F)=tail n ((1+D)*F-F*(1+D)) at H
    rw [show (1+D)*F-F*(1+D)=d D F by unfold d;noncomm_ring] at H
    exact H
  have E:Ktail 0 α hα n=tail n Q:=by unfold Ktail Q;rw [full_smooth_crit]
  rw [E,Hcomm,Hcomm]
  exact ⟨(tail_norm n _).trans (H1.trans (by change M*S2≤C;dsimp [C];nlinarith [mul_nonneg (by positivity : 0≤4*M^2+3*M) hS4])),(tail_norm n _).trans (H2.trans (by change (4*M^2+3*M)*S4≤C;dsimp [C];nlinarith [mul_nonneg hM.le hS2]))⟩
theorem actual_square_inverse_crit (α:ℝ) (hα:1/2≤α) :
    ∃ M>0,∀ n (hN:1≤anchor α n),
      let w:=fun j:ℕ=>1+t (anchor α n) j
      let hw:∀ j,1≤w j:=fun j=>by dsimp [w];linarith [node_nonneg (anchor α n) (by linarith) j]
      IsUnit (Ktail 0 α hα n) ∧
      ∃ B:Seq→L[ℝ] Seq,‖B‖≤M ∧ ∀ x i,B x i=w i^2*Ring.inverse (Ktail 0 α hα n) (inverseWeight (fun j=>w j^2) (fun j=>by nlinarith [hw j]) x) i := by
  obtain ⟨c,hc,hc1,Htail,Hhalf⟩:=common_coercivity_crit α hα
  obtain ⟨C,hC,HC⟩:=uniform_tail_comm2_crit α hα
  let M:=c⁻¹
  refine ⟨M+3*M^2*C+2*M^3*C^2,by dsimp [M];positivity,?_⟩
  intro n hN
  dsimp only
  let w:=fun j:ℕ=>1+t (anchor α n) j
  let hw:∀ j,1≤w j:=fun j=>by dsimp [w];linarith [node_nonneg (anchor α n) (by linarith) j]
  let A:=Ktail 0 α hα n
  have hA:=coercive_unit _ c hc (Htail n)
  refine ⟨hA,?_⟩
  apply square_unclipped_exists (Ring.inverse A) w hw _ (by dsimp [M];positivity)
  intro L hL
  have H:=HC n hN L hL
  exact square_inverse_conjugate A (Ring.inverse A) (truncWeight w hw L hL) (truncInverse w hw L hL)
      (Ring.inverse_mul_cancel _ hA) (Ring.mul_inverse_cancel _ hA)
      (trunc_inverse_law w hw L hL) (trunc_inverse_norm w hw L hL) M C (by dsimp [M];positivity) hC.le
      (inverse_bound _ c hc (Htail n)) H.1 H.2
#print axioms m_smooth5_crit
#print axioms tail_comm_generic
#print axioms uniform_tail_comm2_crit
#print axioms actual_square_inverse_crit
end HilbertCriticalSquareInverse
