import FiniteCompressionInverse
import HilbertSchmidtNuclear

open Matrix Finset NuclearTrace
open scoped InnerProductSpace BigOperators
namespace FiniteNuclearCrossTrace
open FiniteExpDerivative FiniteCrossDerivative FiniteCompressionInverse CoerciveCompression
open NuclearTraceFinite HilbertSchmidtNuclear
set_option maxHeartbeats 1000000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

theorem finite_cross_trace (b : ι→V) (hb : Orthonormal ℝ b) (d : HilbertBasis κ ℝ V)
    (T W : V→L[ℝ] V)
    (hS : IsUnit (extended (projection b) W))
    (hA : HilbertSchmidtCore.IsHS d (projection b*T*(1-projection b)))
    (hB : HilbertSchmidtCore.IsHS d ((1-projection b)*W*projection b*Ring.inverse (extended (projection b) W))) :
    (product d _ _ hA hB).trace=
      (compression b (Ring.inverse (extended (projection b) W))*
        compression b (T*(1-projection b)*W)).trace := by
  let P := projection b
  let D := Ring.inverse (extended P W)
  let N := product d (P*T*(1-P)) ((1-P)*W*P*D) hA hB
  change N.trace=(compression b D*compression b (T*(1-P)*W)).trace
  have hPP : P*P=P := projection_idem b hb
  have hQQ : (1-P)*(1-P)=1-P := by
    calc
      _ = 1-P-P+P*P := by noncomm_ring
      _ = _ := by rw [hPP]; abel
  have hPD : P*D=D*P := (commute_inverse (extended P W) P hS (extended_commute P W hPP)).eq
  have hN : N.op=P*T*(1-P)*W*P*D := by
    rw [product_op]
    calc
      _ = P*T*((1-P)*(1-P))*W*P*D := by noncomm_ring
      _ = _ := by rw [hQQ]
  have hfix : N.op*projection b=N.op := by
    change N.op*P=N.op
    rw [hN]
    calc
      _ = P*T*(1-P)*W*P*(D*P) := by noncomm_ring
      _ = P*T*(1-P)*W*(P*P)*D := by rw [← hPD]; noncomm_ring
      _ = _ := by rw [hPP]
  rw [trace_eq_finite N d b hfix,hN,Matrix.trace_mul_comm,compression_mul]
  have E : compression b (P*T*(1-P)*W*P*D)=compression b (T*(1-P)*W*P*D) := by
    rw [show P*T*(1-P)*W*P*D=P*(T*(1-P)*W*P*D) by noncomm_ring]
    exact compression_P_left b hb _
  change (compression b (P*T*(1-P)*W*P*D)).trace=_
  rw [E]

#print axioms finite_cross_trace
end FiniteNuclearCrossTrace
