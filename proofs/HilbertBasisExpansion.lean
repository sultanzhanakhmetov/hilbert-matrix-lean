import HilbertSpectralAE
import HilbertResidualSpectral
import HilbertWeightedEvaluationSeries
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
open Filter Set MeasureTheory Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertBasisExpansion
open HilbertSpectralAE HilbertResidualSpectral HilbertWeightedEvaluationSeries HilbertWaveDensity
  HilbertTailCompression HilbertTailFinal HilbertSpectralInput HilbertActualTailOperator
  HilbertOperatorRow DualHahnHilbertBasis DualHahnOrthogonality DualHahnCore
set_option maxHeartbeats 800000

theorem basis_hasSum (α:ℝ) (hα:1/2≤α) (n:ℕ) (x:lp (fun _:ℕ=>ℝ) 2) :
    HasSum (fun j:ℕ=>x j • qVec α hα (n+j)) ((hilbertBasis α hα).repr.symm (shift n x)) := by
  let E0:=(hilbertBasis α hα).repr.symm
  have H : HasSum (fun j:ℕ=>E0 (shift n (lp.single 2 j (x j)))) (E0 (shift n x)) :=
    (E0.toContinuousLinearEquiv.toContinuousLinearMap.comp (shift n)).hasSum
      (lp.hasSum_single (by norm_num:(2:ℝ≥0∞)≠⊤) x)
  have EqF : (fun j:ℕ=>E0 (shift n (lp.single 2 j (x j))))=(fun j:ℕ=>x j • qVec α hα (n+j)) := by
    funext j
    rw [show lp.single (E:=fun _:ℕ=>ℝ) 2 j (x j)=x j • lp.single 2 j 1 by rw [← lp.single_smul];simp, map_smul,map_smul,shift_single]
    unfold E0
    rw [(hilbertBasis α hα).repr_symm_single,hilbertBasis_apply]
  have HS : HasSum (fun j:ℕ=>x j • qVec α hα (n+j)) (E0 (shift n x)) := by rw [← EqF];exact H
  exact HS

theorem partial_ae (α:ℝ) (hα:1/2≤α) (n:ℕ) (x:lp (fun _:ℕ=>ℝ) 2) (k:ℕ):
    ⇑(∑ j∈range k,x j • qVec α hα (n+j))=ᵐ[spectralY α](fun y=>∑ j∈range k,x j*q α y (n+j)) := by
    induction k with
    | zero=>simpa  using Lp.coeFn_zero ℝ 2 (spectralY α)
    | succ k ih=>
      rw [sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ j∈range k,x j • qVec α hα (n+j)) (x k • qVec α hα (n+k)),ih,
        Lp.coeFn_smul (x k) (qVec α hα (n+k)),qVec_ae α hα (n+k)] with y h1 h2 h3 h4
      rw [h1,Pi.add_apply,h2,h3,Pi.smul_apply,smul_eq_mul,h4,sum_range_succ]


#print axioms basis_hasSum
#print axioms partial_ae
end HilbertBasisExpansion
