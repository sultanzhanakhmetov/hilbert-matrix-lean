import DoubleSeriesShift

open Filter Finset DoubleSeriesShift
open scoped Topology
namespace DoubleSeriesComplex
set_option maxHeartbeats 1000000
noncomputable def EvalC (A : Array) (r s : ℂ) : ℂ :=
  ∑' mn : ℕ×ℕ, A mn*r^mn.1*s^mn.2

theorem weighted_normC (A : Array) (hA : Summable (fun mn => ‖A mn‖))
    (r s : ℂ) (hr : ‖r‖≤1) (hs : ‖s‖≤1) :
    Summable (fun mn : ℕ×ℕ => ‖A mn*r^mn.1*s^mn.2‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hA
  intro mn
  rw [norm_mul,norm_mul,norm_pow,norm_pow]
  exact (mul_le_of_le_one_right (by positivity : 0≤‖A mn‖*‖r‖^mn.1) (pow_le_one₀ (norm_nonneg _) hs)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hr))

theorem eval_shiftXC (A : Array) (hA : Summable (fun mn => ‖A mn‖)) (r s : ℂ)
    (hr : ‖r‖≤1) (hs : ‖s‖≤1) : EvalC (shiftX A) r s=r*EvalC A r s := by
  have H := (weighted_normC _ (shiftX_norm A hA) r s hr hs).of_norm
  have HA := (weighted_normC _ hA r s hr hs).of_norm
  unfold EvalC
  rw [H.tsum_prod,HA.tsum_prod]
  rw [H.prod.tsum_eq_zero_add]
  simp only [shiftX,zero_mul,tsum_zero,zero_add]
  have E (m n : ℕ) :
      A (m,n)*r^(m+1)*s^n =
        r*(A (m,n)*r^m*s^n) := by rw [pow_succ]; ring
  simp_rw [E,tsum_mul_left]

theorem eval_swapC (A : Array) (r s : ℂ) : EvalC (swap A) r s=EvalC A s r := by
  unfold EvalC
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun mn : ℕ×ℕ => A mn*s^mn.1*r^mn.2)]
  apply tsum_congr
  intro mn
  simp only [swap,Equiv.prodComm_apply,Prod.swap]
  ring

theorem eval_shiftYC (A : Array) (hA : Summable (fun mn => ‖A mn‖)) (r s : ℂ)
    (hr : ‖r‖≤1) (hs : ‖s‖≤1) : EvalC (shiftY A) r s=s*EvalC A r s := by
  rw [shiftY,eval_swapC,eval_shiftXC _ (swap_norm _ hA) s r hs hr,eval_swapC]

theorem eval_addC (A B : Array) (hA : Summable (fun mn => ‖A mn‖)) (hB : Summable (fun mn => ‖B mn‖))
    (r s : ℂ) (hr : ‖r‖≤1) (hs : ‖s‖≤1) : EvalC (fun mn => A mn+B mn) r s=EvalC A r s+EvalC B r s := by
  unfold EvalC
  simp_rw [add_mul]
  exact ((weighted_normC A hA r s hr hs).of_norm).tsum_add ((weighted_normC B hB r s hr hs).of_norm)

theorem eval_subC (A B : Array) (hA : Summable (fun mn => ‖A mn‖)) (hB : Summable (fun mn => ‖B mn‖))
    (r s : ℂ) (hr : ‖r‖≤1) (hs : ‖s‖≤1) : EvalC (fun mn => A mn-B mn) r s=EvalC A r s-EvalC B r s := by
  unfold EvalC
  simp_rw [sub_mul]
  exact ((weighted_normC A hA r s hr hs).of_norm).tsum_sub ((weighted_normC B hB r s hr hs).of_norm)

theorem eval_scaleC (A : Array) (c : ℂ) (r s : ℂ) :
    EvalC (fun mn => c*A mn) r s=c*EvalC A r s := by
  unfold EvalC
  simp_rw [mul_assoc,tsum_mul_left]

theorem eval_originC (r s : ℂ) : EvalC origin r s=1 := by
  unfold EvalC origin
  rw [tsum_eq_sum (s:={(0,0)})]
  · simp
  · intro mn hmn
    simp [show mn≠(0,0) from by simpa using hmn]


#print axioms eval_shiftXC
#print axioms eval_shiftYC
#print axioms eval_subC
#print axioms eval_originC
end DoubleSeriesComplex
