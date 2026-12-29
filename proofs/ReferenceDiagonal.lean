import ReferencePollaczek
import GreenDiagonalBound

open MeasureTheory Set Filter NuclearTrace NuclearSeries GreenTraceShift
open scoped Topology InnerProductSpace ENNReal
namespace ReferenceDiagonal
open ReferencePollaczek GreenSmoothFunctional GreenSmoothSymbol
open DualHahnCore DualHahnGamma DualHahnHilbertBasis DualHahnOrthogonality DualHahnMass InfiniteGreenSpectral
set_option maxHeartbeats 1000000

noncomputable def refFun (U : ℝ → ℝ) (j : ℕ) (y : ℝ) :=
  U (R y)*(q (1/2) y j)^2

theorem refFun_continuous (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (j : ℕ) :
    Continuous (refFun U j) := by
  have H : Continuous (U∘R) := by
    rw [← continuousOn_univ]
    exact hU.continuousOn.comp R_continuous.continuousOn (fun y _ => R_bounds y)
  exact H.mul ((q_continuous (1/2) j).pow 2)

theorem repr_canonical (j : ℕ) :
    (hilbertBasis (1/2) (by norm_num)).repr.symm (canonicalBasis j)=qVec (1/2) (by norm_num) j := by
  rw [canonicalBasis_apply,(hilbertBasis (1/2) (by norm_num)).repr_symm_single,hilbertBasis_apply]

theorem diagonal_eq_spectral (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (j : ℕ) :
    ⟪canonicalBasis j,smoothOp (1/2) (by norm_num) U (canonicalBasis j)⟫_ℝ =
      ∫ y, refFun U j y ∂spectralY (1/2) := by
  rw [← (hilbertBasis (1/2) (by norm_num)).repr.symm.inner_map_map,L2.inner_def]
  apply integral_congr_ae
  have H := smoothOp_spectral (1/2) (by norm_num) U hU (canonicalBasis j)
  filter_upwards [H,qVec_ae (1/2) (by norm_num) j] with y hy hq
  rw [hy,repr_canonical,hq]
  unfold refFun
  change U (R y)*q (1/2) y j*q (1/2) y j=_
  ring

/-- The reference basis diagonal is exactly the article's even
Meixner--Pollaczek moment, written as an integral on the positive half-line. -/
theorem reference_diagonal (U : ℝ → ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (j : ℕ) :
    ⟪canonicalBasis j,smoothOp (1/2) (by norm_num) U (canonicalBasis j)⟫_ℝ =
      2*(∫ x in Ioi (0:ℝ), U (res x)*(p x (2*j))^2/Real.cosh (Real.pi*x)) := by
  rw [diagonal_eq_spectral U hU j,spectral_integral _ (by norm_num) _ (refFun_continuous U hU j),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have H : R (x^2)=res x := by unfold R res; rw [max_eq_left (sq_nonneg x),one_div]
  have E : (p x (2*j))^2=(q (1/2) (x^2) j)^2 := by
    rw [p_even_q,mul_pow,← pow_mul,show j*2=2*j by omega,pow_mul]
    norm_num
  change refFun U j (x^2)*density (1/2) x = 2*(U (res x)*(p x (2*j))^2/Real.cosh (Real.pi*x))
  unfold refFun
  rw [H,E,density_half x hx]
  ring

#print axioms refFun_continuous
#print axioms repr_canonical
#print axioms diagonal_eq_spectral
#print axioms reference_diagonal
end ReferenceDiagonal
