import FourierC3
import GreenChebyshev
import ChebyshevScalar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open MeasureTheory Filter Set NuclearTrace NuclearSeries GreenTraceShift
open scoped Topology InnerProductSpace ENNReal NNReal
namespace GreenSmoothFunctional
open FourierC3 GreenChebyshev ChebyshevDifference ChebyshevScalar
open InfiniteGreenSpectral DualHahnOrthogonality DualHahnHilbertBasis

noncomputable def angleArg (θ : ℝ) := 2+2*Real.cos θ

theorem angleArg_mem (θ : ℝ) : angleArg θ∈Icc (0:ℝ) 4 := by
  have h1 := Real.neg_one_le_cos θ
  have h2 := Real.cos_le_one θ
  constructor <;> unfold angleArg <;> linarith

noncomputable def circleFunction (U : ℝ → ℝ) (θ : ℝ) : ℂ := U (angleArg θ)

theorem circleFunction_periodic (U : ℝ → ℝ) :
    Function.Periodic (circleFunction U) P := by
  intro θ
  unfold circleFunction angleArg P
  rw [Real.cos_add_two_pi]

theorem circleFunction_reflect (U : ℝ → ℝ) (θ : ℝ) :
    circleFunction U (P-θ)=circleFunction U θ := by
  unfold circleFunction angleArg P
  rw [Real.cos_two_pi_sub]

theorem circleFunction_contDiff (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    ContDiff ℝ 3 (circleFunction U) := by
  have ha : ContDiff ℝ 3 angleArg := by unfold angleArg; fun_prop
  have hc : ContDiffOn ℝ 3 (U∘angleArg) univ :=
    hU.comp ha.contDiffOn (fun θ _ => angleArg_mem θ)
  rw [contDiffOn_univ] at hc
  exact Complex.ofRealCLM.contDiff.comp hc

noncomputable def a (U : ℝ → ℝ) : ℕ → ℝ := cosineCoeff (circleFunction U)
noncomputable def a0 (U : ℝ → ℝ) : ℝ := (coeff (circleFunction U) 0).re

theorem a_weighted (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    Summable (fun n => |a U n| *((n:ℝ)+1)^2) :=
  cosineCoeff_weighted _ (circleFunction_contDiff U hU) (circleFunction_periodic U)

/-- The pointwise Chebyshev expansion on the entire compact spectral
interval, not just for values where a denominator is nonzero. -/
theorem U_expansion (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4))
    (x : ℝ) (hx : x∈Icc 0 4) :
    U x=a0 U+∑' n : ℕ, a U n*T (x/2-1) (n+1) := by
  let θ := Real.arccos (x/2-1)
  have hμ1 : -1≤x/2-1 := by linarith [hx.1]
  have hμ2 : x/2-1≤1 := by linarith [hx.2]
  have hcos : Real.cos θ=x/2-1 := Real.cos_arccos hμ1 hμ2
  have hθ : θ∈Icc 0 P := by
    constructor
    · exact Real.arccos_nonneg _
    · exact (Real.arccos_le_pi _).trans (by unfold P; linarith [Real.pi_pos])
  have H := cosine_expansion (circleFunction U) (circleFunction_contDiff U hU)
    (circleFunction_periodic U) θ hθ (circleFunction_reflect U θ)
  have harg : angleArg θ=x := by unfold angleArg; rw [hcos]; ring
  change (U (angleArg θ):ℂ).re = _ at H
  rw [Complex.ofReal_re,harg] at H
  change U x=a0 U+∑' n : ℕ, cosineCoeff (circleFunction U) n*T (x/2-1) (n+1)
  rw [← hcos]
  simp_rw [T_cos,Nat.cast_add,Nat.cast_one]
  exact H

noncomputable def smoothOp (α : ℝ) (ha : 1/2≤α) (U : ℝ → ℝ) : Seq →L[ℝ] Seq :=
  (a0 U) • 1 + chebOp (X α ha) (a U)

theorem smoothOp_spectral (α : ℝ) (ha : 1/2≤α) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (x : Seq) :
    (hilbertBasis α ha).repr.symm (smoothOp α ha U x) =ᵐ[spectralY α]
      fun y => U (R y)*((hilbertBasis α ha).repr.symm x) y := by
  unfold smoothOp
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_add,map_smul]
  filter_upwards [Lp.coeFn_add ((a0 U) • (hilbertBasis α ha).repr.symm x)
      ((hilbertBasis α ha).repr.symm (chebOp (X α ha) (a U) x)),
    Lp.coeFn_smul (a0 U) ((hilbertBasis α ha).repr.symm x),
    chebOp_spectral α ha (a U) (a_weighted U hU) x] with y H1 H2 H3
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at H1 H2
  rw [H1,H2,H3]
  have H := U_expansion U hU (R y) ⟨(R_bounds y).1,(R_bounds y).2⟩
  change U (R y)=a0 U+∑' n, a U n*T (μ y) (n+1) at H
  rw [H]
  ring

noncomputable def smoothDiff (α : ℝ) (ha : 1/2≤α) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :=
  greenChebSeries α ha (a U) (a_weighted U hU)

/-- For every C³ function on [0,4], the actual functional-calculus
difference of the Green operators admits a certified nuclear series. -/
theorem smoothDiff_op (α : ℝ) (ha : 1/2≤α) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    (smoothDiff α ha U hU).op=smoothOp α ha U-smoothOp (1/2) (by norm_num) U := by
  unfold smoothDiff smoothOp
  rw [chebOp_diff]
  abel

#print axioms circleFunction_contDiff
#print axioms U_expansion
#print axioms smoothOp_spectral
#print axioms smoothDiff_op
end GreenSmoothFunctional
