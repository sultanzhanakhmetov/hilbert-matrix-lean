import GreenLogFunctional
import ChebyshevScalar

open NuclearTrace NuclearSeries GreenTraceShift GreenTruncation GreenLogFunctional
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal NNReal
namespace GreenChebyshev
open InfiniteGreenSpectral DualHahnOrthogonality DualHahnHilbertBasis ChebyshevDifference ChebyshevScalar
set_option maxHeartbeats 1000000
local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H
  have HH := congrArg (fun x : Seq => x 0) H
  simpa [w_apply] using HH⟩⟩

noncomputable def X (α : ℝ) (ha : 1/2≤α) : Seq →L[ℝ] Seq :=
  (1/2:ℝ) • greenOp α ha-1

noncomputable def μ (y : ℝ) : ℝ := R y/2-1

theorem μ_bound (y : ℝ) : μ y ∈ Icc (-1:ℝ) 1 := by
  have H := R_bounds y
  constructor <;> unfold μ <;> linarith [H.1,H.2]

theorem X_ae (α : ℝ) (ha : 1/2≤α) (x : Seq) :
    (hilbertBasis α ha).repr.symm (X α ha x) =ᵐ[spectralY α]
      fun y => μ y*((hilbertBasis α ha).repr.symm x) y := by
  unfold X
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_sub,map_smul]
  have E : (hilbertBasis α ha).repr.symm (greenOp α ha x) =
      greenMult α ((hilbertBasis α ha).repr.symm x) := by
    change (hilbertBasis α ha).repr.symm ((hilbertBasis α ha).repr (greenMult α _))=_
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [E]
  filter_upwards [Lp.coeFn_sub ((1/2:ℝ) • greenMult α ((hilbertBasis α ha).repr.symm x))
    ((hilbertBasis α ha).repr.symm x),
    Lp.coeFn_smul (1/2:ℝ) (greenMult α ((hilbertBasis α ha).repr.symm x)),
    greenMult_ae α ((hilbertBasis α ha).repr.symm x)] with y hy hsm hR
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hy hsm
  rw [hy,hsm,hR]
  unfold μ
  ring

theorem T_ae (α : ℝ) (ha : 1/2≤α) (n : ℕ) (x : Seq) :
    (hilbertBasis α ha).repr.symm (T (X α ha) n x) =ᵐ[spectralY α]
      fun y => T (μ y) n*((hilbertBasis α ha).repr.symm x) y := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [T]
  | one => simpa [T] using X_ae α ha x
  | more n ih₀ ih₁ =>
    let f := (hilbertBasis α ha).repr.symm (X α ha (T (X α ha) (n+1) x))
    let g := (hilbertBasis α ha).repr.symm (T (X α ha) n x)
    have E : (hilbertBasis α ha).repr.symm (T (X α ha) (n+2) x) = (2:ℝ) • f-g := by
      rw [T,two_mul,add_mul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply]
      change (hilbertBasis α ha).repr.symm (X α ha (T (X α ha) (n+1) x)+
        X α ha (T (X α ha) (n+1) x)-T (X α ha) n x)=_
      rw [map_sub,map_add,two_smul]
    rw [E]
    filter_upwards [Lp.coeFn_sub ((2:ℝ) • f) g,Lp.coeFn_smul (2:ℝ) f,
      X_ae α ha (T (X α ha) (n+1) x),ih₀,ih₁] with y H1 H2 H3 H4 H5
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at H1 H2
    rw [H1,H2]
    change 2*((hilbertBasis α ha).repr.symm (X α ha (T (X α ha) (n+1) x))) y-
        ((hilbertBasis α ha).repr.symm (T (X α ha) n x)) y=_
    rw [H3,H5,H4,T]
    ring

theorem U_ae (α : ℝ) (ha : 1/2≤α) (n : ℕ) (x : Seq) :
    (hilbertBasis α ha).repr.symm (U (X α ha) n x) =ᵐ[spectralY α]
      fun y => U (μ y) n*((hilbertBasis α ha).repr.symm x) y := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [U]
  | one =>
    rw [U,two_mul,ContinuousLinearMap.add_apply,map_add]
    filter_upwards [Lp.coeFn_add ((hilbertBasis α ha).repr.symm (X α ha x))
      ((hilbertBasis α ha).repr.symm (X α ha x)),X_ae α ha x] with y H1 H2
    rw [H1]
    simp only [Pi.add_apply]
    rw [H2,U]
    ring
  | more n ih₀ ih₁ =>
    let f := (hilbertBasis α ha).repr.symm (X α ha (U (X α ha) (n+1) x))
    let g := (hilbertBasis α ha).repr.symm (U (X α ha) n x)
    have E : (hilbertBasis α ha).repr.symm (U (X α ha) (n+2) x) = (2:ℝ) • f-g := by
      rw [U,two_mul,add_mul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply]
      change (hilbertBasis α ha).repr.symm (X α ha (U (X α ha) (n+1) x)+
        X α ha (U (X α ha) (n+1) x)-U (X α ha) n x)=_
      rw [map_sub,map_add,two_smul]
    rw [E]
    filter_upwards [Lp.coeFn_sub ((2:ℝ) • f) g,Lp.coeFn_smul (2:ℝ) f,
      X_ae α ha (U (X α ha) (n+1) x),ih₀,ih₁] with y H1 H2 H3 H4 H5
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at H1 H2
    rw [H1,H2]
    change 2*((hilbertBasis α ha).repr.symm (X α ha (U (X α ha) (n+1) x))) y-
        ((hilbertBasis α ha).repr.symm (U (X α ha) n x)) y=_
    rw [H3,H5,H4,U]
    ring

theorem T_norm_bound (α : ℝ) (ha : 1/2≤α) (n : ℕ) : ‖T (X α ha) n‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have H : ‖(hilbertBasis α ha).repr.symm (T (X α ha) n x)‖ ≤
      ‖(hilbertBasis α ha).repr.symm x‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [T_ae α ha n x] with y hy
    rw [hy,Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (T_bound _ (μ_bound y) n)
  simpa using H

theorem U_norm_bound (α : ℝ) (ha : 1/2≤α) (n : ℕ) : ‖U (X α ha) n‖≤(n:ℝ)+1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let C : ℝ≥0 := ⟨(n:ℝ)+1,by positivity⟩
  have H : ‖(hilbertBasis α ha).repr.symm (U (X α ha) n x)‖ ≤
      (C:ℝ)*‖(hilbertBasis α ha).repr.symm x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [U_ae α ha n x] with y hy
    rw [hy,Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (U_bound _ (μ_bound y) n) (abs_nonneg _)
  simpa [C] using H

noncomputable def Xdiff (α : ℝ) (ha : 1/2≤α) := (diffSeries α ha).scale (1/2)

theorem Xdiff_op (α : ℝ) (ha : 1/2≤α) :
    (Xdiff α ha).op=X α ha-X (1/2) (by norm_num) := by
  rw [Xdiff,scale_op,← green_diff_eq α ha]
  unfold X
  module

noncomputable def greenChebSeries (α : ℝ) (ha : 1/2≤α)
    (a : ℕ → ℝ) (h : Summable (fun n => |a n| *((n:ℝ)+1)^2)) :=
  chebSeriesDifference (Xdiff α ha) (X α ha) (X (1/2) (by norm_num))
    (U_norm_bound α ha) (T_norm_bound (1/2) (by norm_num)) a h

theorem greenChebSeries_op (α : ℝ) (ha : 1/2≤α)
    (a : ℕ → ℝ) (h : Summable (fun n => |a n| *((n:ℝ)+1)^2)) :
    (greenChebSeries α ha a h).op =
      ∑' n, a n • (T (X α ha) (n+1)-T (X (1/2) (by norm_num)) (n+1)) :=
  chebSeries_op _ _ _ (Xdiff_op α ha) _ _ a h


noncomputable def chebOp (A : Seq →L[ℝ] Seq) (a : ℕ → ℝ) : Seq →L[ℝ] Seq :=
  ∑' n, a n • T A (n+1)

theorem coeff_summable (a : ℕ → ℝ) (h : Summable (fun n => |a n| *((n:ℝ)+1)^2)) :
    Summable (fun n => |a n|) := by
  apply Summable.of_nonneg_of_le (fun n => abs_nonneg _) _ h
  intro n
  have H : (1:ℝ)≤((n:ℝ)+1)^2 := by nlinarith [show 0≤(n:ℝ) by positivity]
  simpa using mul_le_mul_of_nonneg_left H (abs_nonneg (a n))

theorem chebOp_summable (α : ℝ) (ha : 1/2≤α) (a : ℕ → ℝ)
    (h : Summable (fun n => |a n| *((n:ℝ)+1)^2)) :
    Summable (fun n => a n • T (X α ha) (n+1)) := by
  apply Summable.of_norm_bounded (coeff_summable a h)
  intro n
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (T_norm_bound α ha _)

theorem chebOp_diff (α : ℝ) (ha : 1/2≤α) (a : ℕ → ℝ)
    (h : Summable (fun n => |a n| *((n:ℝ)+1)^2)) :
    (greenChebSeries α ha a h).op=chebOp (X α ha) a-chebOp (X (1/2) (by norm_num)) a := by
  rw [greenChebSeries_op,chebOp,chebOp,← (chebOp_summable α ha a h).tsum_sub
    (chebOp_summable (1/2) (by norm_num) a h)]
  simp only [smul_sub]

theorem partial_cheb_ae (α : ℝ) (ha : 1/2≤α) (a : ℕ → ℝ) (x : Seq) (n : ℕ) :
    (hilbertBasis α ha).repr.symm (∑ k ∈ Finset.range n, a k • T (X α ha) (k+1) x)
      =ᵐ[spectralY α] fun y => (∑ k ∈ Finset.range n, a k*T (μ y) (k+1))*((hilbertBasis α ha).repr.symm x) y := by
  induction n with
  | zero => simpa using (Lp.coeFn_zero ℝ 2 (spectralY α))
  | succ n ih =>
    rw [Finset.sum_range_succ,map_add,map_smul]
    filter_upwards [Lp.coeFn_add ((hilbertBasis α ha).repr.symm (∑ k ∈ Finset.range n, a k • T (X α ha) (k+1) x))
      (a n • (hilbertBasis α ha).repr.symm (T (X α ha) (n+1) x)),
      Lp.coeFn_smul (a n) ((hilbertBasis α ha).repr.symm (T (X α ha) (n+1) x)),
      T_ae α ha (n+1) x,ih] with y H1 H2 H3 H4
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at H1 H2
    rw [H1,H2,H3,H4,Finset.sum_range_succ]
    ring

/-- A Chebyshev expansion with degree-squared summable coefficients is
identified with its actual scalar spectral action. -/
theorem chebOp_spectral (α : ℝ) (ha : 1/2≤α) (a : ℕ → ℝ)
    (h : Summable (fun n => |a n| *((n:ℝ)+1)^2)) (x : Seq) :
    (hilbertBasis α ha).repr.symm (chebOp (X α ha) a x) =ᵐ[spectralY α]
      fun y => (∑' n, a n*T (μ y) (n+1))*((hilbertBasis α ha).repr.symm x) y := by
  let L := (hilbertBasis α ha).repr.symm.toLinearIsometry.toContinuousLinearMap
  have hs := (L.comp (ContinuousLinearMap.apply ℝ Seq x)).hasSum
    (chebOp_summable α ha a h).hasSum
  have HS : Tendsto (fun n => (hilbertBasis α ha).repr.symm (∑ k ∈ Finset.range n, a k • T (X α ha) (k+1) x))
      atTop (𝓝 ((hilbertBasis α ha).repr.symm (chebOp (X α ha) a x))) := by
    change HasSum (fun n => (hilbertBasis α ha).repr.symm ((a n • T (X α ha) (n+1)) x)) _ at hs
    simpa only [map_sum,ContinuousLinearMap.smul_apply] using hs.tendsto_sum_nat
  obtain ⟨φ,hφ,hφae⟩ := (tendstoInMeasure_of_tendsto_Lp HS).exists_seq_tendsto_ae
  have HP : ∀ᵐ y ∂spectralY α, ∀ n : ℕ,
      ((hilbertBasis α ha).repr.symm (∑ k ∈ Finset.range n, a k • T (X α ha) (k+1) x)) y =
      (∑ k ∈ Finset.range n, a k*T (μ y) (k+1))*((hilbertBasis α ha).repr.symm x) y :=
    ae_all_iff.mpr (partial_cheb_ae α ha a x)
  filter_upwards [hφae,HP] with y hy hp
  have Hs : Summable (fun n => a n*T (μ y) (n+1)) := by
    apply Summable.of_norm_bounded (coeff_summable a h)
    intro n
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (T_bound _ (μ_bound y) _)
  have Hlim := (Hs.hasSum.tendsto_sum_nat.mul_const (((hilbertBasis α ha).repr.symm x) y)).comp hφ.tendsto_atTop
  exact tendsto_nhds_unique hy (Hlim.congr (fun n => (hp (φ n)).symm))

#print axioms chebOp_diff
#print axioms chebOp_spectral
#print axioms T_norm_bound
#print axioms U_norm_bound
#print axioms greenChebSeries_op
end GreenChebyshev
