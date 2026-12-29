import CenteredGreenTail
import GreenTraceShift

open Filter Set
open scoped Topology
namespace CenteredGreenKernel
open CenteredGreenTail LogEmbeddingScalar GreenTraceShift
set_option maxHeartbeats 1000000

theorem centered_entry_bound (α : ℝ) (ha : 1/2≤α) (i j : ℕ) (hij : i≤j)
    (hz : 1≤X α j) (hδ : |δ α|≤(X α j)^2/2) :
    |greenOp α ha (lp.single 2 i (1:ℝ)) j - 1/X α j|≤16*|δ α|/(X α j)^3 := by
  rw [greenOp_single,max_eq_left hij]
  exact centered_G_bound α ha j hz hδ

theorem centered_entry_eventually (α : ℝ) (ha : 1/2≤α) :
    ∃ n₀ : ℕ, ∀ i j : ℕ, n₀ ≤ i → i ≤ j →
      |greenOp α ha (lp.single 2 i (1:ℝ)) j-1/X α j|≤16*|δ α|/(X α j)^3 := by
  obtain ⟨n₀,H⟩ := eventually_atTop.mp (centered_G_eventually α ha)
  refine ⟨n₀,fun i j hi hij => ?_⟩
  rw [greenOp_single,max_eq_left hij]
  exact H j (hi.trans hij)

theorem leading_kernel (x y N : ℝ) (hx : 0<x) (hy : 0<y) (hN : 0<N) (hxy : x≤y) :
    Real.sqrt (1/x* (1/y))*Real.exp (-|Real.log (x/N)-Real.log (y/N)|/2)=1/y := by
  have Hlog := Real.log_le_log (div_pos hx hN) (div_le_div_of_nonneg_right hxy hN.le)
  rw [abs_of_nonpos (sub_nonpos.mpr Hlog),neg_neg]
  have H : (Real.sqrt (1/x*(1/y))*Real.exp ((Real.log (x/N)-Real.log (y/N))/2))^2=(1/y)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),← Real.exp_nat_mul]
    push_cast
    rw [show 2*((Real.log (x/N)-Real.log (y/N))/2)=Real.log (x/N)-Real.log (y/N) by ring,
      Real.exp_sub,Real.exp_log (div_pos hx hN),Real.exp_log (div_pos hy hN)]
    field_simp
  exact le_antisymm (le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by positivity) H.le)
    (le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by positivity) H.ge)

#print axioms centered_entry_eventually
#print axioms leading_kernel
end CenteredGreenKernel
