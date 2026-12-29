import HilbertTailInverseWeight
import HilbertReciprocalCoercivity
import HilbertWeightedCutoff
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertActualInverseWeight
open HilbertActualTailOperator HilbertTailInverseWeight HilbertReciprocalCoercivity HilbertTailFinal
  HilbertTailCompression HilbertLogCellPartition HilbertUnclippedWeight HilbertBoundedDiagonal
  HilbertWeightConjugation HilbertLogCommutatorOperator HilbertLogCommutatorCheb
  GreenSmoothFunctional GreenTraceShift ChebyshevCommutator CoerciveCompression
set_option maxHeartbeats 1000000

theorem cut_value (α : ℝ) (n j : ℕ) (hN : 1≤anchor α n) (L : ℝ) (hL : 1≤L) :
    1+tlog α (Real.log (anchor α n)) (L-1) (n+j)=min L (1+t (anchor α n) j) := by
  have ht := node_nonneg (anchor α n) (by linarith) j
  have E : CenteredGreenTail.X α (n+j)=HilbertActualWaveError.X α n+j := by
    unfold CenteredGreenTail.X HilbertActualWaveError.X; push_cast;ring
  unfold tlog clip
  rw [E,← show t (anchor α n) j=Real.log (HilbertActualWaveError.X α n+j)-Real.log (anchor α n) from sample_t α n j hN,
    max_eq_right ht]
  by_cases H : L-1≤t (anchor α n) j
  · rw [min_eq_left H,min_eq_left (by linarith)];ring
  · rw [min_eq_right (by linarith),min_eq_right (by linarith)]

theorem diag_single (d : ℕ→ℝ) (C : ℝ) (hC : 0≤C) (hd : ∀ j,|d j|≤C) (j : ℕ) :
    diagOp d C hC hd (lp.single 2 j 1)=d j • lp.single 2 j 1 := by
  apply lp.ext
  funext i
  rw [diagOp_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases h:i=j
  · subst i;simp
  · simp [lp.single_apply,Pi.single_apply,h]

theorem tail_comm (a α : ℝ) (hα : 1/2≤α) (n : ℕ) (hN : 1≤anchor α n) (L : ℝ) (hL : 1≤L) :
    let w:=fun j:ℕ=>1+t (anchor α n) j
    let hw:∀ j,1≤w j := fun j=>by dsimp [w];linarith [node_nonneg (anchor α n) (by linarith) j]
    let W:=truncWeight w hw L hL
    let F:=full a α hα
    let V:=1+P α (Real.log (anchor α n)) (L-1) (by linarith)
    W*Ktail a α hα n-Ktail a α hα n*W=tail n (V*F-F*V) := by
  dsimp only
  apply matrix_ext
  intro i j
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,lp.coeFn_sub,Pi.sub_apply,tail_entry,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,lp.coeFn_sub,Pi.sub_apply]
  -- expand the two diagonal operators on the first term and basis vector
  unfold truncWeight
  rw [diagOp_apply,diag_single, map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [Ktail,tail_entry]
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,lp.coeFn_add,Pi.add_apply]
  unfold P
  rw [diagOp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,diag_single,map_add,
    map_smul,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [← cut_value α n i hN L hL,← cut_value α n j hN L hL]
  ring

theorem uniform_tail_comm (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    ∃ C>0,∀ n (hN : 1≤anchor α n) L (hL : 1≤L),
      let w:=fun j:ℕ=>1+t (anchor α n) j
      let hw:∀ j,1≤w j := fun j=>by dsimp [w];linarith [node_nonneg (anchor α n) (by linarith) j]
      ‖truncWeight w hw L hL*Ktail a α hα n-Ktail a α hα n*truncWeight w hw L hL‖≤C := by
  obtain ⟨M,hM,HM⟩:=diag_comm_norm_uniform α hα
  let S:=∑' j,|GreenSmoothFunctional.a (m a) j| *((j:ℝ)+1)^2
  have hS : 0≤S := tsum_nonneg (fun _=>by positivity)
  refine ⟨1+M*S,by positivity,?_⟩
  intro n hN L hL
  dsimp only
  rw [tail_comm a α hα n hN L hL]
  refine (tail_norm n _).trans ?_
  let D:=P α (Real.log (anchor α n)) (L-1) (by linarith)
  have E : (1+D)*full a α hα-full a α hα*(1+D)=d D (smoothOp α hα (m a)) := by
    rw [full_smooth a α ha hα];unfold d;noncomm_ring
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
  exact (d_smooth_bound α hα D M hM.le HB (m a) (m_smooth a ha)).trans (by dsimp [S];linarith)

theorem actual_weighted_inverse (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    ∃ M>0,∀ n (hN : 1≤anchor α n),
      let w:=fun j:ℕ=>1+t (anchor α n) j
      let hw:∀ j,1≤w j := fun j=>by dsimp [w];linarith [node_nonneg (anchor α n) (by linarith) j]
      IsUnit (Ktail a α hα n) ∧
      ∃ B : HilbertSchurTest.Seq→L[ℝ] HilbertSchurTest.Seq, ‖B‖≤M ∧
        ∀ x i,B x i=w i*Ring.inverse (Ktail a α hα n) (inverseWeight w hw x) i := by
  obtain ⟨c,hc,hc1,Htail,Hhalf⟩:=common_coercivity a α ha hα
  obtain ⟨C,hC,H⟩:=uniform_tail_comm a α ha hα
  refine ⟨c⁻¹+(c⁻¹)^2*C,by positivity,?_⟩
  intro n hN
  dsimp only
  have HK := coercive_unit _ c hc (Htail n)
  exact ⟨HK,weighted_inverse_generic _ _ _ c⁻¹ C (by positivity) hC.le HK
    (inverse_bound _ c hc (Htail n)) (H n hN)⟩

#print axioms actual_weighted_inverse
#print axioms tail_comm
#print axioms uniform_tail_comm
end HilbertActualInverseWeight
