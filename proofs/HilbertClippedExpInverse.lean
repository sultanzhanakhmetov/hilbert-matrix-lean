import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic
open Filter Set
open scoped Topology
namespace HilbertClippedExpInverse
set_option maxHeartbeats 1000000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Small change of an invertible operator under truncated exponential
conjugation gives a uniform bound on weighted solutions. -/
theorem clipped_solution (K V0 W J : V→L[ℝ] V) (M : ℝ) (hM : 0<M)
    (hVK : V0*K=1) (hJW : J*W=1) (hV : ‖V0‖≤M)
    (hsmall : ‖W*K*J-K‖≤1/(2*M))
    (z u : V) (hz : K z=u) :
    ‖W z‖≤2*M*‖W u‖ := by
  let E := W*K*J-K
  have HE : E (W z)=W u-K (W z) := by
    unfold E
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
    have H := congrArg (fun T:V→L[ℝ] V=>T z) hJW
    change J (W z)=z at H
    rw [H,hz]
  have HK : K (W z)=W u-E (W z) := by rw [HE];abel
  have H0 : W z=V0 (K (W z)) := by
    have H := congrArg (fun T:V→L[ℝ] V=>T (W z)) hVK
    exact H.symm
  have H1 : ‖K (W z)‖≤‖W u‖+(1/(2*M))*‖W z‖ := by
    rw [HK]
    exact (norm_sub_le _ _).trans (add_le_add_left ((E.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))) _)
  have H2 : ‖W z‖≤M*(‖W u‖+(1/(2*M))*‖W z‖) := by
    calc
      ‖W z‖=‖V0 (K (W z))‖ := congrArg norm H0
      _ ≤ ‖V0‖*‖K (W z)‖ := V0.le_opNorm _
      _ ≤ _ := mul_le_mul hV H1 (norm_nonneg _) hM.le
  have E' : M*(‖W u‖+(1/(2*M))*‖W z‖)=M*‖W u‖+‖W z‖/2 := by
    field_simp [hM.ne'] <;> ring
  rw [E'] at H2
  linarith

#print axioms clipped_solution
end HilbertClippedExpInverse
