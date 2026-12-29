import HilbertSamplingNorm
import HilbertOperatorRow
open Filter Set
open scoped Topology ENNReal
namespace HilbertWeightedQuadrature
open HilbertLogCellPartition HilbertSamplingNorm HilbertOperatorRow
set_option maxHeartbeats 1000000

/-- Actual weighted `lp` error vector for an operator with a small weighted
matrix defect and an exponentially decreasing pointwise quadrature error. -/
theorem weighted_quad (η : ℝ) (hη : 0<η) :
    ∃ C>0,∀ (N M Q : ℝ),1≤N → 0≤M → 0≤Q →
      ∀ (K A B : Seq→L[ℝ] Seq) (x y : Seq) (u v : ℕ→ℝ),
      (∀ j,y j=(1+t N j)*x j) →
      (∀ j,|y j|≤M*Real.sqrt (1/(X N j))*(1+t N j)*Real.exp (-η*t N j)) →
      (∀ i j,B (lp.single 2 j 1) i=((1+t N i)/(1+t N j))*A (lp.single 2 j 1) i) →
      ‖B‖≤Q/N^2 →
      (∀ i,K x i-A x i=u i) →
      (∀ i,|u i-v i|≤Q/N^2*Real.sqrt (1/(X N i))*Real.exp (-η*t N i)) →
      ∃ e : Seq, (∀ i,e i=(1+t N i)*(K x i-v i)) ∧ ‖e‖≤C*Q*(M+1)/N^2 := by
  obtain ⟨C,hC,H⟩:=sampling_norm η hη
  refine ⟨C,hC,?_⟩
  intro N M Q hN hM hQ K A B x y u v hy hybound HB hB Hu Hq
  have hp : 0<N := by linarith
  have hw (i:ℕ) : 0<1+t N i := by linarith [node_nonneg N hp i]
  obtain ⟨y',hy',hynorm⟩:=H N M hN hM (fun j=>y j) hybound
  have ey : y'=y := by apply lp.ext;funext i;exact hy' i
  rw [ey] at hynorm
  obtain ⟨z,hz,hznorm⟩:=H N (Q/N^2) hN (by positivity) (fun i=>(1+t N i)*(u i-v i)) (by
    intro i
    rw [abs_mul,abs_of_pos (hw i)]
    exact (mul_le_mul_of_nonneg_left (Hq i) (hw i).le).trans_eq (by ring))
  let e:=B y+z
  refine ⟨e,?_,?_⟩
  · intro i
    change (B y) i+z i=_
    rw [weighted_action A B (fun i=>1+t N i) hw HB x y hy i,hz,← Hu]
    ring
  · calc
      ‖e‖≤‖B y‖+‖z‖ := norm_add_le _ _
      _ ≤ ‖B‖*‖y‖+C*(Q/N^2) := add_le_add (ContinuousLinearMap.le_opNorm B y) hznorm
      _ ≤ (Q/N^2)*(C*M)+C*(Q/N^2) := add_le_add_right (mul_le_mul hB hynorm (norm_nonneg _) (by positivity)) _
      _ = _ := by ring

#print axioms weighted_quad
end HilbertWeightedQuadrature
