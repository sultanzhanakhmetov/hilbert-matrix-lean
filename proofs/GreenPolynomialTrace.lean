import GreenSmoothLinearity
import FourierShiftLinearity
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open MeasureTheory Set Filter NuclearTrace NuclearSeries GreenTraceShift GreenTruncation
open scoped Topology InnerProductSpace ENNReal
namespace GreenPolynomialTrace
open GreenSmoothFunctional GreenSmoothSymbol GreenSmoothTraceReduction GreenSmoothLinearity
open FourierShiftSeries FourierShiftLinearity GreenLogCoefficient
set_option maxHeartbeats 1000000

noncomputable def centered (p : Polynomial ℝ) (u : ℝ) := p.eval u-p.eval 0

theorem eval_C3 (p : Polynomial ℝ) : ContDiff ℝ 3 (fun u : ℝ => p.eval u) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    fun_prop

theorem centered_C3 (p : Polynomial ℝ) : ContDiffOn ℝ 3 (centered p) (Icc 0 4) :=
  ((eval_C3 p).sub contDiff_const).contDiffOn

theorem centered_zero (p : Polynomial ℝ) : centered p 0=0 := by simp [centered]

theorem centered_add (p q : Polynomial ℝ) : centered (p+q)=centered p+centered q := by
  funext u
  simp [centered]
  ring

theorem sym_add (U V : ℝ → ℝ) : sym (U+V)=sym U+sym V := by
  funext x
  simp [sym]

theorem sym_smul (c : ℝ) (U : ℝ → ℝ) : sym (c • U)=fun x => (c:ℂ)*sym U x := by
  funext x
  simp [sym,Pi.smul_apply,smul_eq_mul]

theorem tr_zero (α : ℝ) (ha : 1/2≤α) : tr α ha (0:ℝ→ℝ) contDiffOn_const=0 := by
  unfold tr
  rw [NuclearSeries.trace_eq_diagonal _ canonicalBasis,smoothDiff_op,smoothOp_zero,smoothOp_zero,sub_self]
  simp

theorem tr_congr_fun (α : ℝ) (ha : 1/2≤α) (U V : ℝ → ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (hV : ContDiffOn ℝ 3 V (Icc 0 4))
    (E : U=V) : tr α ha U hU=tr α ha V hV := by
  subst V
  rfl

theorem centered_trace (α : ℝ) (ha : 1/2<α) (p : Polynomial ℝ) :
    tr α ha.le (centered p) (centered_C3 p) = (Phi (α-1/2) (sym (centered p))).re := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hpI := (sym_integrable_derivatives _ (centered_C3 p) (centered_zero p)).1
    have hqI := (sym_integrable_derivatives _ (centered_C3 q) (centered_zero q)).1
    rw [tr_congr_fun α ha.le _ _ (centered_C3 (p+q)) ((centered_C3 p).add (centered_C3 q)) (centered_add p q),centered_add]
    change tr α ha.le (centered p+centered q) ((centered_C3 p).add (centered_C3 q)) = _
    rw [tr_add α ha.le _ _ (centered_C3 p) (centered_C3 q),hp,hq,sym_add,
      Phi_add _ (by linarith) _ _ hpI hqI,Complex.add_re]
  | monomial n c =>
    cases n with
    | zero =>
      have E : centered (Polynomial.monomial 0 c)=0 := by
        funext u; simp [centered]
      rw [tr_congr_fun α ha.le _ _ (centered_C3 _) contDiffOn_const E,E]
      change tr α ha.le (0:ℝ→ℝ) contDiffOn_const = _
      rw [tr_zero]
      have H : sym (0:ℝ→ℝ)=0 := by funext x; simp [sym]
      rw [H,Phi_zero,Complex.zero_re]
    | succ n =>
      have E : centered (Polynomial.monomial (n+1) c)=c • powU n := by
        funext u
        simp [centered,powU,Pi.smul_apply,smul_eq_mul]
      rw [tr_congr_fun α ha.le _ _ (centered_C3 _) (contDiffOn_const.smul (powU_C3 n)) E,E]
      change tr α ha.le (c • powU n) (contDiffOn_const.smul (powU_C3 n)) = _
      rw [tr_smul α ha.le (powU n) (powU_C3 n) c,sym_smul,Phi_const_mul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      congr 1
      unfold tr
      rw [smoothTrace_pow,monomial_trace_phi α ha n]
      rfl

#print axioms eval_C3
#print axioms centered_C3
#print axioms centered_trace
end GreenPolynomialTrace
