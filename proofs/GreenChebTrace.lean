import GreenPolynomialTrace
import ChebyshevLipschitz

open MeasureTheory Set Filter NuclearTrace NuclearSeries GreenTraceShift GreenTruncation
open scoped Topology InnerProductSpace ENNReal
namespace GreenChebTrace
open GreenSmoothFunctional GreenSmoothSymbol GreenSmoothTraceReduction GreenSmoothLinearity
open FourierShiftSeries FourierShiftLinearity GreenPolynomialTrace
open GreenChebyshev ChebyshevDifference ChebyshevScalar ChebyshevLipschitz
open DualHahnHilbertBasis DualHahnOrthogonality InfiniteGreenSpectral
set_option maxHeartbeats 1000000
local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H
  have HH := congrArg (fun x : Seq => x 0) H
  simpa [w_apply] using HH⟩⟩

noncomputable def chebPoly (n : ℕ) : Polynomial ℝ :=
  T (Polynomial.C (1/2:ℝ)*Polynomial.X-1) (n+1)

theorem map_T {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (x : A) (n : ℕ) :
    f (T x n)=T (f x) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more n h0 h1 =>
    simp only [T,map_sub,map_mul,map_ofNat,h0,h1]

theorem chebPoly_eval (n : ℕ) (u : ℝ) :
    (chebPoly n).eval u=T (u/2-1) (n+1) := by
  change Polynomial.evalRingHom u (T (Polynomial.C (1/2:ℝ)*Polynomial.X-1) (n+1))=_
  rw [map_T]
  change T ((Polynomial.C (1/2:ℝ)*Polynomial.X-1).eval u) (n+1)=_
  rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one]
  congr 1
  ring

theorem centered_cheb (n : ℕ) (u : ℝ) :
    centered (chebPoly n) u=T (u/2-1) (n+1)-T (-1:ℝ) (n+1) := by
  simp only [centered,chebPoly_eval,zero_div,zero_sub]

theorem smoothOp_cheb (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    smoothOp α ha (centered (chebPoly n)) =
      T (X α ha) (n+1)-T (-1:ℝ) (n+1) • 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply (hilbertBasis α ha).repr.symm.injective
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_sub,map_smul]
  apply Lp.ext
  filter_upwards [smoothOp_spectral α ha _ (centered_C3 (chebPoly n)) x,
    T_ae α ha (n+1) x,
    Lp.coeFn_sub ((hilbertBasis α ha).repr.symm (T (X α ha) (n+1) x))
      (T (-1:ℝ) (n+1) • (hilbertBasis α ha).repr.symm x),
    Lp.coeFn_smul (T (-1:ℝ) (n+1)) ((hilbertBasis α ha).repr.symm x)] with y H1 H2 H3 H4
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at H3 H4
  rw [H1,H3,H2,H4,centered_cheb]
  unfold μ
  ring

theorem cheb_trace (α : ℝ) (ha : 1/2<α) (n : ℕ) :
    (chebDifference (Xdiff α ha.le) (X α ha.le) (X (1/2) (by norm_num)) n).trace =
      (Phi (α-1/2) (sym (centered (chebPoly n)))).re := by
  rw [← centered_trace α ha (chebPoly n)]
  unfold tr
  apply NuclearSeries.trace_congr _ _ canonicalBasis
  rw [chebDifference_op _ _ _ (Xdiff_op α ha.le),smoothDiff_op,smoothOp_cheb,smoothOp_cheb]
  abel

#print axioms chebPoly_eval
#print axioms centered_cheb
#print axioms smoothOp_cheb
#print axioms cheb_trace
end GreenChebTrace
