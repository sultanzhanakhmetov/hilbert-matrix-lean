import OneSidedExpFactor
import HilbertReciprocalCoercivity
open Filter Set MeasureTheory NormedSpace
open scoped Topology ENNReal InnerProductSpace
namespace HilbertWienerHopfInverse
open OneSidedExpFactor OneSidedAlgebra OneSidedOperators TriangularFactorization
  LogEmbeddingHilbert LogEmbeddingFunctional LogEmbeddingHalfline LogEmbeddingAdjoint LogEmbeddingCompressionProj
  LogEmbeddingExpCorrection LogEmbeddingExpStrong LogEmbeddingCompressionInverse
  ReferenceSymbolAnalytic ReferenceSymbolSmooth HilbertReciprocalCoercivity CoerciveCompression
set_option maxHeartbeats 1500000

theorem reversed_exp (a α:ℝ) (ha:0<a) (hα:1/2≤α) (s:ℝ) :
    NormedSpace.exp ℝ (s • slim α hα (U a))=Am a α ha hα s*Ap a α ha hα s := by
  rw [← split_V a α ha hα,add_comm (Vp a α ha hα),Am,Ap]
  exact exp_smul_split _ _ s (V_commute a α ha hα).symm

theorem halfline_inverse (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    Ring.inverse (Khalf a α hα)=
      (posProj*Ap a α ha hα 1*posProj+negProj)*
      (posProj*Am a α ha hα 1*posProj+negProj) := by
  have HE : slim α hα (m a)=Am a α ha hα (-1)*Ap a α ha hα (-1) := by
    have H := slim_exp_scaled α hα (U a) (U_smooth a ha) (-1)
    have E : expSym (-1) (U a)=m a := by funext u;simp [expSym,m]
    change NormedSpace.exp ℝ ((-1:ℝ) • slim α hα (U a))=slim α hα (expSym (-1) (U a)) at H
    rw [E] at H
    rw [← H,reversed_exp a α ha hα (-1)]
  unfold Khalf extended
  rw [HE]
  have E : ∀ A:H→L[ℝ] H,A+1-posProj=A+negProj := by intro A;rw [proj_pos_eq];abel
  rw [E]
  have hPQ : posProj+negProj=1 := by rw [add_comm,proj_add]
  exact block_inverse posProj negProj
    (Am a α ha hα (-1)) (Am a α ha hα 1)
    (Ap a α ha hα (-1)) (Ap a α ha hα 1)
    hPQ OneSidedExpFactor.pos_idem negProj_idem pos_neg_zero LogEmbeddingSmoothHS.neg_pos_zero
    (Am_triangular a α ha hα (-1)) (Am_triangular a α ha hα 1)
    (Ap_triangular a α ha hα (-1)) (Ap_triangular a α ha hα 1)
    (by simpa using Am_inverse a α ha hα (-1)) (Am_inverse a α ha hα 1)
    (by simpa using Ap_inverse a α ha hα (-1)) (Ap_inverse a α ha hα 1)

#print axioms reversed_exp
#print axioms halfline_inverse
end HilbertWienerHopfInverse
