import GreenSmoothFunctional
import GreenSmoothSymbol

open MeasureTheory Set Filter NuclearTrace NuclearSeries GreenTraceShift GreenTruncation
open scoped Topology InnerProductSpace ENNReal
namespace GreenDiagonalBound
open GreenSmoothFunctional GreenSmoothSymbol GreenChebyshev
open DualHahnHilbertBasis DualHahnOrthogonality InfiniteGreenSpectral GreenLogFunctional
set_option maxHeartbeats 1000000

/-- Domination of scalar symbols passes to their actual diagonal matrix
elements in the Green functional calculus. -/
theorem diagonal_domination (α : ℝ) (ha : 1/2≤α) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (M : ℝ) (hM : 0≤M)
    (hbound : ∀ u∈Icc (0:ℝ) 4, |U u|≤M*u) (x : Seq) :
    |⟪x,smoothOp α ha U x⟫_ℝ|≤M*⟪x,greenOp α ha x⟫_ℝ := by
  let e := (hilbertBasis α ha).repr.symm
  have HG : e (greenOp α ha x)=greenMult α (e x) := by
    change (hilbertBasis α ha).repr.symm ((hilbertBasis α ha).repr (greenMult α _))=_
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [← e.inner_map_map,← e.inner_map_map x (greenOp α ha x),L2.inner_def,L2.inner_def,HG,← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (L2.integrable_inner (e x) (e (smoothOp α ha U x))).norm
    ((L2.integrable_inner (e x) (greenMult α (e x))).const_mul M)
  filter_upwards [smoothOp_spectral α ha U hU x, greenMult_ae α (e x)] with y hy hz
  change |(e (smoothOp α ha U x)) y*(e x) y|≤M*((greenMult α (e x)) y*(e x) y)
  rw [hy,hz,show U (R y)*e x y*e x y=U (R y)*(e x y)^2 by ring,
    abs_mul,abs_of_nonneg (sq_nonneg (e x y))]
  have H := mul_le_mul_of_nonneg_right (hbound (R y) (R_bounds y)) (sq_nonneg (e x y))
  convert H using 1 <;> ring

theorem symbol_linear_bound (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (h0 : U 0=0) :
    ∃ M≥0, ∀ x∈Icc (0:ℝ) 4, |U x|≤M*x := by
  let U1 := derivWithin U (Icc 0 4)
  have Huniq : UniqueDiffOn ℝ (Icc (0:ℝ) 4) := uniqueDiffOn_Icc (by norm_num)
  have hU1 : ContDiffOn ℝ 2 U1 (Icc 0 4) := hU.derivWithin Huniq (by norm_num)
  obtain ⟨M,hM,hMbound⟩ := compact_bound U1 hU1.continuousOn
  refine ⟨M,hM,fun x hx => ?_⟩
  have H := (convex_Icc (0:ℝ) 4).norm_image_sub_le_of_norm_derivWithin_le
    (hU.differentiableOn (by norm_num))
    (fun y hy => by simpa [Real.norm_eq_abs,U1] using hMbound y hy)
    (by norm_num : (0:ℝ)∈Icc 0 4) hx
  simpa [h0,Real.norm_eq_abs,abs_of_nonneg hx.1] using H

theorem reference_green_diagonal_bound (j : ℕ) :
    ⟪canonicalBasis j,greenOp (1/2) (by norm_num) (canonicalBasis j)⟫_ℝ ≤ 4/((j:ℝ)+1) := by
  rw [canonicalBasis_apply,lp.inner_single_left]
  change (greenOp (1/2) (by norm_num) (lp.single 2 j (1:ℝ)) j)*1 ≤ _
  rw [mul_one,greenOp_single,max_self]
  have H (k : ℕ) : 1/InfiniteGreenCore.c (1/2) (j+k) ≤
      4*(1/((j:ℝ)+k+1)-1/((j:ℝ)+k+2)) := by
    unfold InfiniteGreenCore.c
    push_cast
    have h : 0≤(j:ℝ)+(k:ℝ) := by positivity
    field_simp
    nlinarith
  have HS := InfiniteGreenCore.shifted_resistance_summable (1/2) (by norm_num) j
  have HH := HS.hasSum.tendsto_sum_nat
  have Hfinite (n : ℕ) : (∑ k ∈ Finset.range n, 1/InfiniteGreenCore.c (1/2) (j+k)) ≤ 4/((j:ℝ)+1) := by
    have E (n : ℕ) : (∑ k ∈ Finset.range n, (1/((j:ℝ)+k+1)-1/((j:ℝ)+k+2)))=
         1/((j:ℝ)+1)-1/((j:ℝ)+n+1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,ih]
        push_cast
        have E : (j:ℝ)+n+2=(j:ℝ)+(n+1)+1 := by ring
        rw [E]
        ring
    calc
      _ ≤ ∑ k ∈ Finset.range n, 4*(1/((j:ℝ)+k+1)-1/((j:ℝ)+k+2)) := Finset.sum_le_sum (fun k _ => H k)
      _ = 4*(1/((j:ℝ)+1)-1/((j:ℝ)+n+1)) := by rw [← Finset.mul_sum,E]
      _ ≤ _ := by
        have HH : 0≤1/((j:ℝ)+n+1) := by positivity
        simp only [div_eq_mul_inv,one_mul] at HH ⊢
        linarith
  exact le_of_tendsto HH (Eventually.of_forall Hfinite)

theorem reference_diagonal_decay (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (h0 : U 0=0) :
    ∃ C≥0, ∀ j : ℕ, |⟪canonicalBasis j,smoothOp (1/2) (by norm_num) U (canonicalBasis j)⟫_ℝ| ≤ C/((j:ℝ)+1) := by
  obtain ⟨M,hM,hb⟩ := symbol_linear_bound U hU h0
  refine ⟨4*M,by positivity,fun j => ?_⟩
  have H := diagonal_domination (1/2) (by norm_num) U hU M hM hb (canonicalBasis j)
  refine H.trans ((mul_le_mul_of_nonneg_left (reference_green_diagonal_bound j) hM).trans_eq ?_)
  ring

#print axioms diagonal_domination
#print axioms symbol_linear_bound
#print axioms reference_green_diagonal_bound
#print axioms reference_diagonal_decay
end GreenDiagonalBound
