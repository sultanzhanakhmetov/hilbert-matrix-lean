import HilbertTaylorQuadratic
import HilbertMidpointLocalError
open Filter Set
open scoped Topology Interval
namespace HilbertQuadratureProduct
open HilbertMidpointGeometry HilbertMidpointLocalError HilbertTaylorQuadratic
set_option maxHeartbeats 1000000

theorem product_error (N X A B : ℝ) (hN : 0<N) (hX : 1≤X) (hA : 0≤A) (hB : 0≤B)
    (f f1 f2 g g1 g2 : ℝ→ℝ)
    (Hf : ∀ z∈Icc (lo N X) (hi N X),HasDerivWithinAt f (f1 z) (Icc (lo N X) (hi N X)) z)
    (Hf1 : ∀ z∈Icc (lo N X) (hi N X),HasDerivWithinAt f1 (f2 z) (Icc (lo N X) (hi N X)) z)
    (Hg : ∀ z∈Icc (lo N X) (hi N X),HasDerivWithinAt g (g1 z) (Icc (lo N X) (hi N X)) z)
    (Hg1 : ∀ z∈Icc (lo N X) (hi N X),HasDerivWithinAt g1 (g2 z) (Icc (lo N X) (hi N X)) z)
    (Af : ∀ z∈Icc (lo N X) (hi N X), |f z|≤A ∧ |f1 z|≤A ∧ |f2 z|≤A)
    (Bg : ∀ z∈Icc (lo N X) (hi N X), |g z|≤B ∧ |g1 z|≤B ∧ |g2 z|≤B) :
    |(∫ z:ℝ in lo N X..hi N X,f z*g z)-f (node N X)*g (node N X)/X|≤13*A*B/X^3 := by
  let S:=Icc (lo N X) (hi N X)
  let c:=node N X
  let p:=fun z:ℝ=>f z*g z
  let p1:=fun z:ℝ=>f1 z*g z+f z*g1 z
  let p2:=fun z:ℝ=>f2 z*g z+2*f1 z*g1 z+f z*g2 z
  have hc : c∈S := node_between N X hN hX
  have HP (z:ℝ) (hz:z∈S) : HasDerivWithinAt p (p1 z) S z := by
    exact (Hf z hz).mul (Hg z hz)
  have HP1 (z:ℝ) (hz:z∈S) : HasDerivWithinAt p1 (p2 z) S z := by
    convert ((Hf1 z hz).mul (Hg z hz)).add ((Hf z hz).mul (Hg1 z hz)) using 1 <;> dsimp [p2] <;> ring
  have Hb0 (z:ℝ) (hz:z∈S) : |p z|≤A*B := by
    dsimp [p];rw [abs_mul]
    exact mul_le_mul (Af z hz).1 (Bg z hz).1 (abs_nonneg _) hA
  have Hb1 (z:ℝ) (hz:z∈S) : |p1 z|≤2*A*B := by
    have h := Af z hz
    have h' := Bg z hz
    dsimp [p1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul h.2.1 h'.1 (abs_nonneg _) hA,mul_le_mul h.1 h'.2.1 (abs_nonneg _) hA]
  have Hb2 (z:ℝ) (hz:z∈S) : |p2 z|≤4*A*B := by
    have h := Af z hz
    have h' := Bg z hz
    dsimp [p2]
    refine ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)),abs_mul]
    linarith [mul_le_mul h.2.2 h'.1 (abs_nonneg _) hA,mul_le_mul h.2.1 h'.2.1 (abs_nonneg _) hA,
      mul_le_mul h.1 h'.2.2 (abs_nonneg _) hA,
      mul_le_mul_of_nonneg_left (mul_le_mul h.2.1 h'.2.1 (abs_nonneg _) hA) (by norm_num : 0≤(2:ℝ))]
  have Hcont : ContinuousOn p S := fun z hz=>(HP z hz).continuousWithinAt
  have HT (z:ℝ) (hz:z∈S) : |p z-(p c+p1 c*(z-c))|≤(4*A*B)*(z-c)^2 :=
    taylor_bound p p1 p2 _ _ c z _ hc hz (by positivity) HP HP1 Hb2
  have E := smooth_cell_error N X (p c) (p1 c) (4*A*B) hN hX (by positivity) p Hcont HT
  refine E.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [Hb0 c hc,Hb1 c hc]

#print axioms product_error
end HilbertQuadratureProduct
