import Hilbert18UniformOmitted5
import HilbertCriticalTail
import HilbertCriticalOmitted5
import HilbertTailSquareSchur
import CenteredGreenSquareOperator
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace Hilbert18UniformOmittedTail
open HilbertOmittedTailOps HilbertRetainedTailOps HilbertRetainedTail HilbertActualWaveError HilbertTailSchurEstimate HilbertSchurTest HilbertRetainedOperatorEntry HilbertWFlat GreenSmoothFunctional HilbertWTailCombined HilbertTailFinal HilbertGreenTailOps HilbertCriticalRetained HilbertCriticalOmitted5 HilbertTailSquareSchur HilbertTailCompression CenteredGreenSquareOperator
open HilbertWOmittedBound HilbertWOmittedScale HilbertOmittedUnclipped
set_option maxHeartbeats 1500000

open Hilbert18UniformOmitted5
theorem omitted_square_ops_uniform (Pmax α:ℝ) (hmax:0≤Pmax) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 Pmax,∀ b:ℝ,0<b→b≤X α n→
    ∃ A B:Seq→L[ℝ] Seq, ‖A‖≤C/(n:ℝ)^2 ∧ ‖B‖≤C/(n:ℝ)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=smoothOp α hα (Uomit a (ρ n)) (lp.single 2 (n+j) 1) (n+i)) ∧
      (∀ i j,B (lp.single 2 j 1) i=(weight (X α n) b i/weight (X α n) b j)^2*A (lp.single 2 j 1) i) := by
  obtain ⟨C,hC,H⟩:=omitted_unclipped5_uniform Pmax α hmax hα 2
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with n Hn a ha b hb hbN
  let A0:=smoothOp α hα (Uomit a (ρ n))
  obtain ⟨B0,hA0,hB0,HB0⟩:=Hn a ha (Real.log b)
  let A:=tail n A0
  let B:=tail n B0
  have HA(i j:ℕ):A (lp.single 2 j 1) i=A0 (lp.single 2 (n+j) 1) (n+i):=tail_entry n A0 i j
  refine ⟨A,B,(tail_norm n A0).trans (hA0.trans_eq (by simp only [inv_pow,div_eq_mul_inv])),
    (tail_norm n B0).trans (hB0.trans_eq (by simp only [inv_pow,div_eq_mul_inv])),HA,?_⟩
  intro i j
  unfold B
  rw [tail_entry,HB0,HilbertOmittedTailOps.full_tail_weight α b n i hb hbN,HilbertOmittedTailOps.full_tail_weight α b n j hb hbN,HA]


#print axioms omitted_square_ops_uniform
end Hilbert18UniformOmittedTail
