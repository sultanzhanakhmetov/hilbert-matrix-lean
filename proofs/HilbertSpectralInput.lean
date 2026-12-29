import HilbertPositiveRate
import CenteredGreenKernel
import HilbertSamplingNorm
import HilbertActualQuadrature
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertSpectralInput
open HilbertTailFinal HilbertActualTailOperator HilbertTailCompression HilbertTailPivot HilbertOperatorRow
  HilbertActualQuadrature HilbertLogCellPartition HilbertSamplingNorm HilbertPivotLogBounds
set_option maxHeartbeats 1500000

noncomputable def spectralU (t:ℝ):=Real.exp (-t/2)
noncomputable def source (α:ℝ) (hα:1/2≤α) (n:ℕ):Seq :=
  Real.sqrt (anchor α n) • (shift n).adjoint (GreenTraceShift.greenOp α hα e0)

theorem sample_exp (N:ℝ) (hN:0<N) (j:ℕ) :
    sample N spectralU j=Real.sqrt N/X N j := by
  have hX:0<X N j:=by unfold X;positivity
  unfold sample spectralU t HilbertMidpointGeometry.node
  have H : (Real.sqrt (1/X N j)*Real.exp (-Real.log (X N j/N)/2))^2=(Real.sqrt N/X N j)^2:=by
    rw [mul_pow,Real.sq_sqrt (by positivity),← Real.exp_nat_mul]
    push_cast
    rw [show (2:ℝ)*(-Real.log (X N j/N)/2)= -Real.log (X N j/N) by ring,Real.exp_neg,
      Real.exp_log (div_pos hX hN),div_pow,Real.sq_sqrt hN.le]
    field_simp
  exact le_antisymm (le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by positivity) H.le)
    (le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by positivity) H.ge)

theorem weighted_source (α:ℝ) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,1≤anchor α n →
      let N:=anchor α n
      ∃ e:Seq,(∀ j,e j=(1+t N j)*(source α hα n j-sample N spectralU j)) ∧ ‖e‖≤C/N^2 := by
  obtain ⟨B,hB,HB⟩:=sampling_norm (1/2) (by norm_num)
  let D:=16*|CenteredGreenTail.δ α|
  have hD:0≤D:=by dsimp [D];positivity
  refine ⟨B*(D+1),by positivity,?_⟩
  have HG:=CenteredGreenTail.centered_G_eventually α hα
  obtain ⟨n0,H0⟩:=eventually_atTop.mp HG
  filter_upwards [eventually_ge_atTop n0] with n hn hN
  dsimp only
  let N:=anchor α n
  have hp:0<N:=by dsimp [N];linarith
  have Hpoint (j:ℕ):|source α hα n j-sample N spectralU j|≤D/N^2*sample N spectralU j := by
    rw [source,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,shift_adjoint_coordinate,sample_exp N hp j]
    have E : X N j=CenteredGreenTail.X α (n+j):=by unfold X N anchor CenteredGreenTail.X HilbertActualWaveError.X;push_cast;ring
    have H := H0 (n+j) (by omega)
    rw [← E] at H
    rw [show e0=lp.single 2 0 (1:ℝ) from rfl,GreenTraceShift.greenOp_single,max_eq_left (Nat.zero_le _)]
    rw [← mul_one_div,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have HX: N≤X N j:=by unfold X;linarith [Nat.cast_nonneg (α:=ℝ) j]
    have HXpos:0<X N j:=hp.trans_le HX
    calc
      _ ≤ Real.sqrt N*(D/(X N j)^3):=mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt N*(D/(N^2*X N j)):=by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        apply div_le_div_of_nonneg_left hD (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le HX 2) HXpos.le]
      _ = _:=by ring
  obtain ⟨e,he,hen⟩:=HB N (D/N^2) hN (by positivity) (fun j=>(1+t N j)*(source α hα n j-sample N spectralU j)) (by
    intro j
    have ht:=node_nonneg N hp j
    rw [abs_mul,abs_of_nonneg (by linarith)]
    exact (mul_le_mul_of_nonneg_left (Hpoint j) (by linarith)).trans_eq (by unfold sample spectralU;ring))
  refine ⟨e,he,hen.trans ?_⟩
  calc
    _ = B*D/N^2:=by ring
    _ ≤ _:=by gcongr;linarith

#print axioms sample_exp
#print axioms weighted_source
end HilbertSpectralInput
