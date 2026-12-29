import GreenSmoothFunctional
import GreenSmoothSymbol
open MeasureTheory Set Filter Complex
open scoped Topology InnerProductSpace
namespace HilbertSmoothEntry
open GreenSmoothFunctional InfiniteGreenSpectral DualHahnHilbertBasis DualHahnOrthogonality DualHahnCore GreenSmoothSymbol
set_option maxHeartbeats 1000000

theorem smooth_entry (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (i j : ℕ) :
    smoothOp α ha U (lp.single 2 j 1) i =
      ∫ x in Ioi (0:ℝ), U (res x)*q α (x^2) i*q α (x^2) j*DualHahnGamma.density α x := by
  have H := smoothOp_spectral α ha U hU (lp.single 2 j 1)
  rw [(hilbertBasis α ha).repr_symm_single,hilbertBasis_apply] at H
  let f := (hilbertBasis α ha).repr.symm (smoothOp α ha U (lp.single 2 j 1))
  have E : smoothOp α ha U (lp.single 2 j 1) i=⟪qVec α ha i,f⟫_ℝ := by
    dsimp [f]
    rw [← hilbertBasis_apply α ha i,← (hilbertBasis α ha).repr_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  rw [E,L2.inner_def]
  have H1 : (∫ y, ⟪qVec α ha i y,f y⟫_ℝ ∂spectralY α)=
    ∫ y, U (R y)*q α y i*q α y j ∂spectralY α := by
    apply integral_congr_ae
    filter_upwards [qVec_ae α ha i,qVec_ae α ha j,H] with y hi hj hf
    change f y = U (R y) * qVec α ha j y at hf
    rw [hi,hf,hj]
    change (U (R y)*q α y j)*q α y i = U (R y)*q α y i*q α y j
    ring
  -- normalize the L² inner integrand
  rw [H1]
  have HU : Continuous (fun y=>U (R y)) := hU.continuousOn.comp_continuous R_continuous (fun y=>R_bounds y)
  rw [spectral_integral α ha _ ((HU.mul (q_continuous α i)).mul (q_continuous α j))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change U (R (x^2))*q α (x^2) i*q α (x^2) j*DualHahnGamma.density α x = U (res x)*q α (x^2) i*q α (x^2) j*DualHahnGamma.density α x
  congr 3
  unfold R res
  rw [max_eq_left (sq_nonneg x),one_div]

#print axioms smooth_entry
end HilbertSmoothEntry
