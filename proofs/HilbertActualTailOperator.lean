import HilbertTailFinal
import HilbertTailCompression
import HilbertKernelMidpointSum
open Filter Set
open scoped Topology ENNReal
namespace HilbertActualTailOperator
open HilbertTailFinal HilbertTailCompression HilbertTailSchurEstimate HilbertActualWaveError HilbertWFlat HilbertRetainedTail GreenSmoothFunctional
set_option maxHeartbeats 1000000

noncomputable def full (a α : ℝ) (hα : 1/2≤α) : HilbertSchurTest.Seq→L[ℝ] HilbertSchurTest.Seq :=
  1-C0 a • GreenTraceShift.greenOp α hα+smoothOp α hα (Wspec a)

noncomputable def Ktail (a α : ℝ) (hα : 1/2≤α) (n : ℕ) : HilbertSchurTest.Seq→L[ℝ] HilbertSchurTest.Seq :=
  tail n (full a α hα)

theorem Ktail_entry (a α : ℝ) (hα : 1/2≤α) (n i j : ℕ) :
    Ktail a α hα n (lp.single 2 j 1) i=Kentry a α hα n i j := by
  rw [Ktail,tail_entry]
  unfold full Kentry
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    lp.coeFn_add,Pi.add_apply,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  simp [ContinuousLinearMap.one_apply,lp.single_apply,Pi.single_apply,eq_comm]

theorem anchor_X (α : ℝ) (n j : ℕ) :
    HilbertLogCellPartition.X (anchor α n) j=X α n+j := by unfold HilbertLogCellPartition.X anchor;ring

theorem omega_equal (α : ℝ) (n j : ℕ) :
    sw (X α n) j=Real.sqrt (1/HilbertLogCellPartition.X (anchor α n) j) := by rw [anchor_X];rfl

theorem sample_t (α : ℝ) (n j : ℕ) (hN : 1≤anchor α n) :
    HilbertLogCellPartition.t (anchor α n) j=HilbertLogRowSum.left (X α n) j-Real.log (anchor α n) := by
  unfold HilbertLogCellPartition.t HilbertMidpointGeometry.node HilbertLogRowSum.left
  rw [anchor_X,Real.log_div (by unfold anchor at hN;linarith [Nat.cast_nonneg (α:=ℝ) j]) (by linarith)]

theorem sample_weight (α : ℝ) (n j : ℕ) (hN : 1≤anchor α n) :
    weight (X α n) (anchor α n) j=1+HilbertLogCellPartition.t (anchor α n) j := by
  rw [sample_t α n j hN];unfold weight HilbertLogRowSum.left;ring

theorem Eentry_sample (a α : ℝ) (hα : 1/2≤α) (n i j : ℕ) (hN : 1≤anchor α n) :
    Eentry a α hα n i j = Ktail a α hα n (lp.single 2 j 1) i-(if i=j then 1 else 0)-
      Real.sqrt (1/HilbertLogCellPartition.X (anchor α n) i)*
      Real.sqrt (1/HilbertLogCellPartition.X (anchor α n) j)*
      HilbertKernelRegularity.kernel a (HilbertLogCellPartition.t (anchor α n) i-HilbertLogCellPartition.t (anchor α n) j) := by
  rw [Ktail_entry]
  unfold Eentry
  rw [omega_equal α n i,omega_equal α n j,sample_t α n i hN,sample_t α n j hN]
  rw [show HilbertLogRowSum.left (X α n) i-Real.log (anchor α n) -
      (HilbertLogRowSum.left (X α n) j-Real.log (anchor α n))=
      HilbertLogRowSum.left (X α n) i-HilbertLogRowSum.left (X α n) j by ring]
  rfl

#print axioms Ktail_entry
#print axioms Eentry_sample
#print axioms sample_weight
end HilbertActualTailOperator
