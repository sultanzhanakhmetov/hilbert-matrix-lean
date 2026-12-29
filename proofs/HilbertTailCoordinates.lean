import HilbertFinitePivot
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertTailCoordinates
open HilbertTailCompression HilbertFinitePivot HilbertOperatorRow
set_option maxHeartbeats 1000000

theorem shift_after (n j:ℕ) (x:Seq) : shift n x (n+j)=x j := by
  have H : ⟪shift n (lp.single 2 j (1:ℝ)),shift n x⟫_ℝ=⟪lp.single 2 j (1:ℝ),x⟫_ℝ :=
    (shiftIso n).inner_map_map _ _
  rw [shift_single,lp.inner_single_left,lp.inner_single_left] at H
  simpa using H

theorem shift_tail_identity (n:ℕ) (x:Seq) (hx:∀ i<n,x i=0) :
    shift n ((shift n).adjoint x)=x := by
  apply lp.ext
  funext i
  by_cases hi:i<n
  · rw [shift_before n _ i hi,hx i hi]
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [shift_after,shift_adjoint_coordinate]

theorem shift_tail_solve (n:ℕ) (M:Seq→L[ℝ] Seq) (x s:Seq) (hx:∀ i<n,x i=0)
    (H:∀ i≥n,M x i=s i) (hU:IsUnit (tail n M)) :
    x=shift n (Ring.inverse (tail n M) ((shift n).adjoint s)) := by
  have Ht : tail n M ((shift n).adjoint x)=(shift n).adjoint s := by
    unfold tail
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,shift_tail_identity n x hx]
    apply lp.ext
    funext j
    rw [shift_adjoint_coordinate,shift_adjoint_coordinate,H _ (by omega)]
  have E := congrArg (fun A:Seq→L[ℝ] Seq=>A ((shift n).adjoint x)) (Ring.inverse_mul_cancel (tail n M) hU)
  change Ring.inverse (tail n M) (tail n M ((shift n).adjoint x))=(shift n).adjoint x at E
  rw [Ht] at E
  rw [E,shift_tail_identity n x hx]

#print axioms shift_after
#print axioms shift_tail_solve
end HilbertTailCoordinates
