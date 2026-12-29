import HilbertLocalProduct

open Filter Set Finset
open scoped Topology
namespace HilbertJetNorm
open HilbertLocalProduct
set_option maxHeartbeats 1500000

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

noncomputable def jet5 (f : ℝ→A) (x : ℝ) : ℝ :=
  ∑ m∈range 6, ‖iteratedDeriv m f x‖/(m.factorial:ℝ)

theorem jet5_nonneg (f : ℝ→A) (x : ℝ) : 0≤jet5 f x :=
  sum_nonneg (fun i hi => by positivity)

theorem jet5_mul (f g : ℝ→A) (x : ℝ) (hf : ContDiffAt ℝ 5 f x) (hg : ContDiffAt ℝ 5 g x) :
    jet5 (fun y => f y*g y) x≤jet5 f x*jet5 g x := by
  let u := fun m : ℕ => ‖iteratedDeriv m f x‖/(m.factorial:ℝ)
  let v := fun m : ℕ => ‖iteratedDeriv m g x‖/(m.factorial:ℝ)
  have hu (m : ℕ) : 0≤u m := by dsimp [u]; positivity
  have hv (m : ℕ) : 0≤v m := by dsimp [v]; positivity
  have H (m : ℕ) (hm : m<6) :
      ‖iteratedDeriv m (fun y => f y*g y) x‖/(m.factorial:ℝ)≤
      ∑ i∈range (m+1),u i*v (m-i) := by
    have h1 : ContDiffAt ℝ m f x := hf.of_le (by exact_mod_cast (show m≤5 by omega))
    have h2 : ContDiffAt ℝ m g x := hg.of_le (by exact_mod_cast (show m≤5 by omega))
    have H := div_le_div_of_nonneg_right (local_mul_deriv f g x m h1 h2) (by positivity : 0≤(m.factorial:ℝ))
    refine H.trans_eq ?_
    rw [sum_div]
    apply sum_congr rfl
    intro i hi
    have him : i≤m := Nat.le_of_lt_succ (mem_range.mp hi)
    dsimp [u,v]
    interval_cases m <;> interval_cases i <;> norm_num [Nat.choose,Nat.factorial] <;> ring
  unfold jet5
  change (∑ m∈range 6, ‖iteratedDeriv m (fun y => f y*g y) x‖/(m.factorial:ℝ))≤
    (∑ m∈range 6,u m)*(∑ m∈range 6,v m)
  refine (sum_le_sum (fun m hm => H m (mem_range.mp hm))).trans ?_
  rw [← sub_nonneg]
  norm_num [sum_range_succ]
  ring_nf
  linarith only [mul_nonneg (hu 1) (hv 5),
    mul_nonneg (hu 2) (hv 4),
    mul_nonneg (hu 2) (hv 5),
    mul_nonneg (hu 3) (hv 3),
    mul_nonneg (hu 3) (hv 4),
    mul_nonneg (hu 3) (hv 5),
    mul_nonneg (hu 4) (hv 2),
    mul_nonneg (hu 4) (hv 3),
    mul_nonneg (hu 4) (hv 4),
    mul_nonneg (hu 4) (hv 5),
    mul_nonneg (hu 5) (hv 1),
    mul_nonneg (hu 5) (hv 2),
    mul_nonneg (hu 5) (hv 3),
    mul_nonneg (hu 5) (hv 4),
    mul_nonneg (hu 5) (hv 5)]

theorem jet5_bound (f : ℝ→A) (x K : ℝ) (hK : 0≤K) (H : ∀ m≤5, ‖iteratedDeriv m f x‖≤K) :
    jet5 f x≤6*K := by
  unfold jet5
  calc
    _ ≤ ∑ _m∈range 6,K := by
      apply sum_le_sum
      intro m hm
      have hf : 1≤(m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
      apply (div_le_iff₀ (by positivity : 0<(m.factorial:ℝ))).2
      exact (H m (by have Hm := mem_range.mp hm; omega)).trans (by simpa using mul_le_mul_of_nonneg_left hf hK)
    _ = _ := by simp

#print axioms jet5_mul
#print axioms jet5_bound
end HilbertJetNorm
