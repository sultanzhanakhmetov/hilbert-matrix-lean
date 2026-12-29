import HilbertFinitePivot
import HilbertSpectralInverse
import HilbertActualTailPivot
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertJacobiTail
open HilbertFinitePivot HilbertSpectralInverse HilbertTailCompression HilbertTailPivot
  HilbertOperatorRow CoerciveCompression HilbertActualTailOperator HilbertReciprocalCoercivity
set_option maxHeartbeats 1000000

theorem det_tail (A M : Seq→L[ℝ] Seq) (hAM:A*M=1) (n:ℕ) (hT:IsUnit (tail n M)) :
    (prefixMat A (n+1)).det=(prefixMat A n).det*(Ring.inverse (tail n M) e0) 0 := by
  let v:=Ring.inverse (tail n M) e0
  let x:=M (shift n v)
  have Ht : tail n M v=e0 := congrArg (fun T:Seq→L[ℝ] Seq=>T e0)
    (Ring.mul_inverse_cancel (tail n M) hT)
  have H : (shift n).adjoint x=e0 := Ht
  have Hcoord (j:ℕ) : x (n+j)=e0 j := by
    rw [← shift_adjoint_coordinate,H]
  have Hx : A x=shift n v := congrArg (fun T:Seq→L[ℝ] Seq=>T (shift n v)) hAM
  have Hlast : x n=1 := by simpa [e0] using Hcoord 0
  have Hsup (j:ℕ) (hj:n<j):x j=0 := by
    have E : j=n+(j-n):=by omega
    rw [E,Hcoord]
    have hn:j-n≠0:=by omega
    simp [e0,lp.single_apply,Pi.single_apply,hn]
  have Hzero (i:ℕ) (hi:i<n) : A x i=0 := by rw [Hx,shift_before n v i hi]
  have Hnn : shift n v n=v 0 := by
    have Hinner : ⟪shift n (lp.single 2 0 (1:ℝ)),shift n v⟫_ℝ=⟪lp.single 2 0 (1:ℝ),v⟫_ℝ :=
      (shiftIso n).inner_map_map _ _
    rw [shift_single,Nat.add_zero,lp.inner_single_left,lp.inner_single_left] at Hinner
    simpa using Hinner
  rw [prefix_det_step A n x Hsup Hlast Hzero,Hx,Hnn]

theorem actual_det_tail (a α:ℝ) (ha:0<a) (hα:1/2≤α) (n:ℕ) :
    (prefixMat (h a α hα) (n+1)).det=(prefixMat (h a α hα) n).det*
      (Ring.inverse (Ktail a α hα n) e0) 0 := by
  obtain ⟨c,hc,_,Hc,_⟩:=common_coercivity a α ha hα
  exact det_tail _ _ (spectral_inverse a α ha hα) n (coercive_unit _ c hc (Hc n))

#print axioms det_tail
#print axioms actual_det_tail
end HilbertJacobiTail
