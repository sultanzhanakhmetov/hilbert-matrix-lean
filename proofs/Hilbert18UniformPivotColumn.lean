import Hilbert18UniformTail1
import HilbertCriticalTail
import HilbertPivotColumn
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace Hilbert18UniformPivotColumn
open HilbertWeightedToPlain HilbertTailCompression HilbertTailPivot HilbertOperatorRow HilbertActualTailOperator HilbertTailFinal HilbertTailSchurEstimate HilbertActualQuadrature HilbertKernelRegularity HilbertMidpointGeometry HilbertPivotGeometry HilbertPivotColumn HilbertCriticalTail
set_option maxHeartbeats 1500000
open Hilbert18UniformTail1
theorem shifted_column_uniform (Pmax α : ℝ) (hmax:0≤Pmax)  (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 Pmax, 1≤anchor α n →
    let N:=anchor α n
    let z:=(shift 1).adjoint (Ktail a α hα n e0)
    ∃ e:Seq, ‖e‖≤C/N^2 ∧
      ∀ i,z i=sw (HilbertActualWaveError.X α n) 0*
        (sample (N+1) (fun t=>plus a (t+d N)) i+e i) := by
  obtain ⟨C,hC,H⟩:=tail_lemma_uniform Pmax α hmax hα
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with n Hn a ha hN
  dsimp only
  let N:=anchor α n
  let X0:=HilbertActualWaveError.X α n
  have hN' : 1≤N:=hN
  have hNpos : 0<N:=by linarith
  have hNX : N≤X0:=by unfold N X0 anchor;linarith
  have hX : 0<X0:=hNpos.trans_le hNX
  have hsw : 0<sw X0 0:=sw_pos X0 hX 0
  obtain ⟨A,B,hA,hB,hdiag,hcol,HA,HB⟩:=Hn a ha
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


#print axioms shifted_column_uniform
end Hilbert18UniformPivotColumn
