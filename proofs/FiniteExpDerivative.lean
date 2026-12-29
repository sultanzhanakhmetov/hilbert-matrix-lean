import FiniteJacobi
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Matrix
open scoped InnerProductSpace
namespace FiniteExpDerivative
set_option maxHeartbeats 1000000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def entry (u v : V) : (V→L[ℝ] V)→L[ℝ] ℝ :=
  (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ V v)

noncomputable def compression (b : ι→V) (T : V→L[ℝ] V) : Matrix ι ι ℝ :=
  fun i j => ⟪b i,T (b j)⟫_ℝ

noncomputable def expCompression (b : ι→V) (B : V→L[ℝ] V) (s : ℝ) : Matrix ι ι ℝ :=
  compression b (NormedSpace.exp ℝ (s • B))

theorem entry_exp_deriv (B : V→L[ℝ] V) (u v : V) (s : ℝ) :
    HasDerivAt (fun t => entry u v (NormedSpace.exp ℝ (t • B)))
      (entry u v (B*NormedSpace.exp ℝ (s • B))) s :=
  (entry u v).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' B s)

theorem expCompression_deriv (b : ι→V) (B : V→L[ℝ] V) (s : ℝ) (i j : ι) :
    HasDerivAt (fun t => expCompression b B t i j)
      (compression b (B*NormedSpace.exp ℝ (s • B)) i j) s :=
  entry_exp_deriv B (b i) (b j) s

theorem expCompression_logdet_deriv (b : ι→V) (B : V→L[ℝ] V) (s : ℝ) (C : Matrix ι ι ℝ)
    (hC : expCompression b B s*C=1) (hC' : C*expCompression b B s=1) :
    HasDerivAt (fun t => Real.log ((expCompression b B t).det))
      ((C*compression b (B*NormedSpace.exp ℝ (s • B))).trace) s :=
  FiniteJacobi.logdet_deriv_jacobi (expCompression b B) _ C s hC hC'
    (expCompression_deriv b B s)

/-- The finite matrix correction is exactly the cross term whenever matrix
compression of a product splits into its prefix product and cross block. -/
theorem jacobi_cross_deriv (b : ι→V) (B : V→L[ℝ] V) (s : ℝ) (C X : Matrix ι ι ℝ)
    (hC : expCompression b B s*C=1) (hC' : C*expCompression b B s=1)
    (hCross : compression b (B*NormedSpace.exp ℝ (s • B)) =
      compression b B*expCompression b B s+X) :
    HasDerivAt (fun t => Real.log ((expCompression b B t).det)-t*(compression b B).trace)
      ((C*X).trace) s := by
  have E : (C*(compression b B*expCompression b B s)).trace=(compression b B).trace := by
    rw [Matrix.trace_mul_comm,Matrix.mul_assoc,hC,mul_one]
  -- the derivative of the scalar linear term is exactly the original trace
  simpa [hCross,Matrix.mul_add,Matrix.trace_add,E] using
    ((expCompression_logdet_deriv b B s C hC hC').sub ((hasDerivAt_id s).mul_const (compression b B).trace))

#print axioms entry_exp_deriv
#print axioms expCompression_logdet_deriv
#print axioms jacobi_cross_deriv
end FiniteExpDerivative
