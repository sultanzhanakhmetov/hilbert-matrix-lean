import OperatorExpGeneric
import LogEmbeddingSmoothHS
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace GreenSpectralExp
open GreenTraceShift GreenSmoothFunctional InfiniteGreenSpectral DualHahnHilbertBasis DualHahnOrthogonality
open OperatorExpGeneric LogEmbeddingHilbert LogEmbeddingFunctional LogEmbeddingSmoothHS HilbertSchmidtConvergence
set_option maxHeartbeats 1000000

local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H'
  have HH := congrArg (fun x : Seq => x 0) H'
  simpa [w_apply] using HH⟩⟩

theorem smoothOp_smul_exact (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (s : ℝ) :
    smoothOp α ha (fun u => s*U u)=s • smoothOp α ha U := by
  apply ContinuousLinearMap.ext
  intro x
  let E := (hilbertBasis α ha).repr.symm
  apply E.injective
  apply Lp.ext
  have Hs : ContDiffOn ℝ 3 (fun u => s*U u) (Icc 0 4) := contDiffOn_const.mul hU
  have H1 := smoothOp_spectral α ha _ Hs x
  have H2 := smoothOp_spectral α ha U hU x
  change E (smoothOp α ha (fun u => s*U u) x) =ᵐ[spectralY α] E (s • smoothOp α ha U x)
  rw [map_smul]
  filter_upwards [H1,H2,Lp.coeFn_smul s (E (smoothOp α ha U x))] with y h1 h2 h3
  rw [h1,h3]
  change s*U (R y)*(E x) y=s*(E (smoothOp α ha U x)) y
  rw [h2]
  ring

theorem smooth_power_spectral (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (m : ℕ) (x : Seq) :
    (hilbertBasis α ha).repr.symm (((smoothOp α ha U)^m) x)=ᵐ[spectralY α]
      fun y => U (R y)^m*((hilbertBasis α ha).repr.symm x) y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    filter_upwards [smoothOp_spectral α ha U hU (((smoothOp α ha U)^m) x),ih] with y hy he
    rw [hy,he,pow_succ']
    ring

noncomputable def partialExp (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (N : ℕ) (x : Seq) : SpectralSpace α :=
  (hilbertBasis α ha).repr.symm (∑ m∈Finset.range N, ((m.factorial:ℝ)⁻¹) • (((smoothOp α ha U)^m) x))

theorem partial_ae (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (N : ℕ) (x : Seq) :
    ⇑(partialExp α ha U N x)=ᵐ[spectralY α]
      fun y => (∑ m∈Finset.range N, ((m.factorial:ℝ)⁻¹)*U (R y)^m)*((hilbertBasis α ha).repr.symm x) y := by
  let E := (hilbertBasis α ha).repr.symm
  induction N with
  | zero =>
    unfold partialExp
    simp only [Finset.range_zero,Finset.sum_empty,map_zero,zero_mul]
    exact Lp.coeFn_zero ℝ 2 (spectralY α)
  | succ N ih =>
    unfold partialExp
    rw [Finset.sum_range_succ,map_add,map_smul]
    filter_upwards [Lp.coeFn_add (partialExp α ha U N x) (((N.factorial:ℝ)⁻¹) • E (((smoothOp α ha U)^N) x)),
      Lp.coeFn_smul ((N.factorial:ℝ)⁻¹) (E (((smoothOp α ha U)^N) x)),
      ih,smooth_power_spectral α ha U hU N x] with y h1 h2 h3 h4
    change (partialExp α ha U N x+((N.factorial:ℝ)⁻¹) • E (((smoothOp α ha U)^N) x)) y=_
    rw [h1]
    change partialExp α ha U N x y+(((N.factorial:ℝ)⁻¹) • E (((smoothOp α ha U)^N) x)) y=_
    rw [h2,h3]
    change _+((N.factorial:ℝ)⁻¹)*E (((smoothOp α ha U)^N) x) y=_
    rw [h4,Finset.sum_range_succ]
    ring

theorem real_exp_sum (u : ℝ) :
    HasSum (fun m : ℕ => ((m.factorial:ℝ)⁻¹)*u^m) (Real.exp u) := by
  have H := (NormedSpace.expSeries_summable' (𝕂:=ℝ) u).hasSum
  have E : NormedSpace.exp ℝ u=∑' m : ℕ, ((m.factorial:ℝ)⁻¹) • u^m :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=ℝ)) u
  rw [← E,← Real.exp_eq_exp_ℝ] at H
  exact H

theorem smooth_exp_spectral (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (x : Seq) :
    (hilbertBasis α ha).repr.symm (NormedSpace.exp ℝ (smoothOp α ha U) x)=ᵐ[spectralY α]
      fun y => Real.exp (U (R y))*((hilbertBasis α ha).repr.symm x) y := by
  let E := (hilbertBasis α ha).repr.symm
  have H : HasSum (fun m => ((m.factorial:ℝ)⁻¹) • (((smoothOp α ha U)^m) x))
      (NormedSpace.exp ℝ (smoothOp α ha U) x) := exp_apply_hasSum _ _
  have HT : Tendsto (fun N => partialExp α ha U N x) atTop
      (𝓝 (E (NormedSpace.exp ℝ (smoothOp α ha U) x))) :=
    E.continuous.continuousAt.tendsto.comp H.tendsto_sum_nat
  obtain ⟨m,hm,Hm⟩ := (tendstoInMeasure_of_tendsto_Lp HT).exists_seq_tendsto_ae
  have HA := ae_all_iff.mpr (fun N => partial_ae α ha U hU N x)
  filter_upwards [Hm,HA] with y hy hall
  have HE (N : ℕ) : partialExp α ha U N x y=(∑ j∈Finset.range N,((j.factorial:ℝ)⁻¹)*U (R y)^j)*(E x) y := hall N
  simp_rw [HE] at hy
  have HL := ((real_exp_sum (U (R y))).tendsto_sum_nat.mul_const ((E x) y)).comp hm.tendsto_atTop
  exact tendsto_nhds_unique hy HL

theorem smooth_exp_exact (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    NormedSpace.exp ℝ (smoothOp α ha U)=smoothOp α ha (fun u => Real.exp (U u)) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (hilbertBasis α ha).repr.symm.injective
  apply Lp.ext
  exact (smooth_exp_spectral α ha U hU x).trans
    (smoothOp_spectral α ha _ (Real.contDiff_exp.comp_contDiffOn hU) x).symm

theorem smooth_exp_scaled (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (s : ℝ) :
    NormedSpace.exp ℝ (s • smoothOp α ha U)=smoothOp α ha (fun u => Real.exp (s*U u)) := by
  rw [← smoothOp_smul_exact α ha U hU s]
  exact smooth_exp_exact α ha _ (contDiffOn_const.mul hU)

theorem exp_offdiag_HSConv (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (s : ℝ) {ι : Type*} (b : HilbertBasis ι ℝ H) :
    HSConv b (fun n => LogEmbeddingHalfline.negProj*(lift n (NormedSpace.exp ℝ (s • smoothOp α ha U))*LogEmbeddingHalfline.posProj))
      (LogEmbeddingHalfline.negProj*(slim α ha (fun u => Real.exp (s*U u))*LogEmbeddingHalfline.posProj)) := by
  simp_rw [smooth_exp_scaled α ha U hU s]
  exact offdiag_smooth_HSConv α ha _ (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hU)) b

#print axioms smooth_power_spectral
#print axioms smooth_exp_exact
#print axioms exp_offdiag_HSConv
end GreenSpectralExp
