import GreenSmoothTraceReduction

open MeasureTheory Filter Set NuclearTrace NuclearSeries GreenTraceShift GreenTruncation
open scoped Topology InnerProductSpace ENNReal
namespace GreenSmoothLinearity
open GreenSmoothFunctional DualHahnHilbertBasis DualHahnOrthogonality

theorem smoothOp_add (α : ℝ) (ha : 1/2≤α) (U V : ℝ → ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (hV : ContDiffOn ℝ 3 V (Icc 0 4)) :
    smoothOp α ha (U+V)=smoothOp α ha U+smoothOp α ha V := by
  apply ContinuousLinearMap.ext
  intro x
  apply (hilbertBasis α ha).repr.symm.injective
  rw [ContinuousLinearMap.add_apply,map_add]
  apply Lp.ext
  filter_upwards [smoothOp_spectral α ha (U+V) (hU.add hV) x,smoothOp_spectral α ha U hU x,
    smoothOp_spectral α ha V hV x,Lp.coeFn_add ((hilbertBasis α ha).repr.symm (smoothOp α ha U x))
      ((hilbertBasis α ha).repr.symm (smoothOp α ha V x))] with y H H1 H2 H3
  simp only [Pi.add_apply] at H H3
  rw [H,H3,H1,H2]
  ring

theorem smoothOp_smul (α : ℝ) (ha : 1/2≤α) (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (c : ℝ) :
    smoothOp α ha (c • U)=c • smoothOp α ha U := by
  have hc : ContDiffOn ℝ 3 (c • U) (Icc 0 4) := contDiffOn_const.smul hU
  apply ContinuousLinearMap.ext
  intro x
  apply (hilbertBasis α ha).repr.symm.injective
  rw [ContinuousLinearMap.smul_apply,map_smul]
  apply Lp.ext
  filter_upwards [smoothOp_spectral α ha (c • U) hc x,smoothOp_spectral α ha U hU x,
    Lp.coeFn_smul c ((hilbertBasis α ha).repr.symm (smoothOp α ha U x))] with y H H1 H2
  simp only [Pi.smul_apply,smul_eq_mul] at H H2
  rw [H,H2,H1]
  ring

theorem smoothOp_zero (α : ℝ) (ha : 1/2≤α) : smoothOp α ha (0:ℝ→ℝ)=0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply (hilbertBasis α ha).repr.symm.injective
  rw [ContinuousLinearMap.zero_apply,map_zero]
  apply Lp.ext
  filter_upwards [smoothOp_spectral α ha (0:ℝ→ℝ) contDiffOn_const x,
    Lp.coeFn_zero ℝ 2 (spectralY α)] with y H1 H2
  rw [H2]
  simpa using H1

noncomputable def tr (α : ℝ) (ha : 1/2≤α) (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) : ℝ :=
  (smoothDiff α ha U hU).trace

theorem tr_add (α : ℝ) (ha : 1/2≤α) (U V : ℝ → ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (hV : ContDiffOn ℝ 3 V (Icc 0 4)) :
    tr α ha (U+V) (hU.add hV)=tr α ha U hU+tr α ha V hV := by
  let S := smoothDiff α ha U hU
  let T := smoothDiff α ha V hV
  have HS := (S.diag_abs_summable canonicalBasis)
  have HT := (T.diag_abs_summable canonicalBasis)
  unfold tr
  rw [(smoothDiff α ha (U+V) (hU.add hV)).trace_eq_diagonal canonicalBasis,
    S.trace_eq_diagonal canonicalBasis,T.trace_eq_diagonal canonicalBasis,
    smoothDiff_op,smoothOp_add α ha U V hU hV,smoothOp_add (1/2) (by norm_num) U V hU hV]
  have E : smoothOp α ha U + smoothOp α ha V -
      (smoothOp (1/2) (by norm_num) U+smoothOp (1/2) (by norm_num) V)=S.op+T.op := by
    rw [show S.op=smoothOp α ha U-smoothOp (1/2) (by norm_num) U from smoothDiff_op α ha U hU,
      show T.op=smoothOp α ha V-smoothOp (1/2) (by norm_num) V from smoothDiff_op α ha V hV]
    abel
  rw [E]
  simp_rw [ContinuousLinearMap.add_apply,inner_add_right]
  exact (show Summable (fun i => ⟪canonicalBasis i,S.op (canonicalBasis i)⟫_ℝ) from
    (by simpa [Real.norm_eq_abs] using HS : Summable (fun i => ‖⟪canonicalBasis i,S.op (canonicalBasis i)⟫_ℝ‖)).of_norm).tsum_add
    (show Summable (fun i => ⟪canonicalBasis i,T.op (canonicalBasis i)⟫_ℝ) from
    (by simpa [Real.norm_eq_abs] using HT : Summable (fun i => ‖⟪canonicalBasis i,T.op (canonicalBasis i)⟫_ℝ‖)).of_norm)

theorem tr_smul (α : ℝ) (ha : 1/2≤α) (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (c : ℝ) :
    tr α ha (c • U) (contDiffOn_const.smul hU)=c*tr α ha U hU := by
  let S := smoothDiff α ha U hU
  unfold tr
  have E : (smoothDiff α ha (c • U) (contDiffOn_const.smul hU)).op=(S.scale c).op := by
    rw [smoothDiff_op,smoothOp_smul α ha U hU c,smoothOp_smul (1/2) (by norm_num) U hU c,
      scale_op,show S.op=smoothOp α ha U-smoothOp (1/2) (by norm_num) U from smoothDiff_op α ha U hU,smul_sub]
  rw [NuclearSeries.trace_congr _ _ canonicalBasis E,scale_trace]

#print axioms smoothOp_add
#print axioms smoothOp_smul
#print axioms tr_add
#print axioms tr_smul
end GreenSmoothLinearity
