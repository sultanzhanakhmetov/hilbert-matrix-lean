import HilbertLogCommutatorSquareCheb
import HilbertSquareConjugation
import HilbertWeightedCutoff
import HilbertSmoothNormBound5
open Filter Set Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertWeightedCutoff5
open HilbertLogCommutatorSquareCheb HilbertWeightConjugation HilbertBoundedDiagonal HilbertLogCommutatorCheb ChebyshevCommutator GreenTraceShift GreenSmoothFunctional HilbertSquareConjugation HilbertSmoothNormBound5 HilbertChebSecondSeries
set_option maxHeartbeats 1500000
local instance : Nontrivial Seq := ⟨⟨GreenTraceShift.w 0,0,by
  intro H
  have HH := congrArg (fun x : Seq => x 0) H
  simpa [GreenTraceShift.w_apply] using HH⟩⟩

theorem a_weighted5 (U:ℝ→ℝ) (hU:ContDiffOn ℝ 5 U (Icc 0 4)) :
    Summable (fun n=>|a U n| *((n:ℝ)+1)^4) :=
  FourierC5.cosineCoeff_weighted5 _ (circleFunction_contDiff5 U hU) (circleFunction_periodic U)

theorem weighted_smooth2_bound (α:ℝ) (ha:1/2≤α) :
    ∃ M>0,∀ b L:ℝ,∀ hL:0≤L,∀ U:ℝ→ℝ,∀ hU:ContDiffOn ℝ 5 U (Icc 0 4),
    ‖(1+P α b L hL)^2*smoothOp α ha U*(invW α b L hL)^2‖≤
      ‖smoothOp α ha U‖+M*(∑' n,|a U n| *((n:ℝ)+1)^4) := by
  obtain ⟨M,hM,H⟩:=diag_dX_bounds α ha
  refine ⟨4*M^2+5*M,by positivity,?_⟩
  intro b L hL U hU
  let D:=P α b L hL
  have HH:=H (tlog α b L) L hL (tlog_bound α b L hL) (tlog_lipschitz α b L)
  change ‖d D (GreenChebyshev.X α ha)‖≤M ∧ ‖d D (d D (GreenChebyshev.X α ha))‖≤M at HH
  have HS:=a_weighted5 U hU
  have HS2:=weighted2_of_weighted4 (a U) HS
  have Hs3 : ContDiffOn ℝ 3 U (Icc 0 4) := hU.of_le (by norm_num)
  have H1:=d_smooth_bound α ha D M hM.le HH.1 U Hs3
  have H2:=d2_smooth_bound α ha D M hM.le HH.1 HH.2 U HS
  have Hle : (∑' n,|a U n| *((n:ℝ)+1)^2)≤∑' n,|a U n| *((n:ℝ)+1)^4 := by
    apply HS2.tsum_le_tsum _ HS
    intro n
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hn:1≤(n:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact pow_le_pow_right₀ hn (by norm_num)
  apply (square_conjugate_norm D (smoothOp α ha U) _ (invW_bound α b L hL) (W_inv_eq α b L hL)).trans
  have HE:=mul_le_mul_of_nonneg_left Hle hM.le
  linarith
#print axioms a_weighted5
#print axioms weighted_smooth2_bound
end HilbertWeightedCutoff5
