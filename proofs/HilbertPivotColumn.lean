import HilbertWeightedToPlain
import HilbertActualQuadrature
import HilbertActualTailPivot
import HilbertPivotGeometry
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPivotColumn
open HilbertWeightedToPlain HilbertTailCompression HilbertTailPivot HilbertOperatorRow
  HilbertActualTailOperator HilbertTailFinal HilbertTailSchurEstimate
  HilbertActualQuadrature HilbertKernelRegularity HilbertMidpointGeometry HilbertPivotGeometry
set_option maxHeartbeats 1500000

theorem anchor_next (α:ℝ) (n:ℕ) : anchor α (n+1)=anchor α n+1 := by
  unfold anchor HilbertActualWaveError.X
  push_cast
  ring

theorem shifted_node (N:ℝ) (hN:1≤N) (i:ℕ) :
    HilbertLogCellPartition.t N (i+1)-HilbertLogCellPartition.t N 0=
      HilbertLogCellPartition.t (N+1) i+d N := by
  unfold HilbertLogCellPartition.t HilbertLogCellPartition.X node d
  push_cast
  rw [show N+1/2+(↑i+1)=N+1+1/2+(i:ℝ) by ring]
  rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity)]
  ring

theorem shifted_column (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop, 1≤anchor α n →
    let N:=anchor α n
    let z:=(shift 1).adjoint (Ktail a α hα n e0)
    ∃ e:Seq, ‖e‖≤C/N^2 ∧
      ∀ i,z i=sw (HilbertActualWaveError.X α n) 0*
        (sample (N+1) (fun t=>plus a (t+d N)) i+e i) := by
  obtain ⟨C,hC,H⟩:=tail_lemma a α ha hα
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with n Hn hN
  dsimp only
  let N:=anchor α n
  let X0:=HilbertActualWaveError.X α n
  have hN' : 1≤N:=hN
  have hNpos : 0<N:=by linarith
  have hNX : N≤X0:=by unfold N X0 anchor;linarith
  have hX : 0<X0:=hNpos.trans_le hNX
  have hsw : 0<sw X0 0:=sw_pos X0 hX 0
  obtain ⟨A,B,hA,hB,hdiag,hcol,HA,HB⟩:=Hn
  let e:= (sw X0 0)⁻¹ • (shift 1).adjoint (A e0)
  have Hcol := column_norm A B (weight X0 N) (weight_ge_one X0 N hNpos hNX) (fun i j=>by rw [HA];exact HB i j) 0
  have Hplain : ‖(shift 1).adjoint (A e0)‖≤C*sw X0 0/N^2 := Hcol.trans hcol
  refine ⟨e,?_,?_⟩
  · unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hsw)]
    calc
      _ ≤ (sw X0 0)⁻¹*(C*sw X0 0/N^2) := mul_le_mul_of_nonneg_left Hplain (inv_nonneg.mpr hsw.le)
      _ = C/N^2 := by field_simp [hsw.ne']
  · intro i
    rw [shift_adjoint_coordinate]
    have Hi := Eentry_sample a α hα n (1+i) 0 hN
    have Ht := shifted_node N hN' i
    have Hdp : 0≤d N:=(geometry_pivot N hN').1
    have Htp := HilbertLogCellPartition.node_nonneg (N+1) (by positivity) i
    rw [show 1+i=i+1 by omega,if_neg (by omega),sub_zero] at Hi
    change Eentry a α hα n (i+1) 0=Ktail a α hα n e0 (i+1)-_ at Hi
    rw [Ht,kernel_plus a _ (by linarith)] at Hi
    have EX : HilbertLogCellPartition.X N (i+1)=HilbertLogCellPartition.X (N+1) i:=by
      unfold HilbertLogCellPartition.X;push_cast;ring
    rw [EX,← omega_equal α n 0] at Hi
    have He : e i=(sw X0 0)⁻¹*Eentry a α hα n (1+i) 0 := by
      unfold e
      rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,shift_adjoint_coordinate]
      rw [show e0=lp.single 2 0 (1:ℝ) from rfl,HA]
    rw [He,show 1+i=i+1 by omega]
    unfold sample
    rw [Hi]
    change Ktail a α hα n e0 (i+1)=_
    field_simp [hsw.ne']
    ring

#print axioms anchor_next
#print axioms shifted_node
#print axioms shifted_column
end HilbertPivotColumn
