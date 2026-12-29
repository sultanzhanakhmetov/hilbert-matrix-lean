import CenteredGreenRowBound

open Filter Set Finset
open scoped Topology
namespace CenteredGreenErrorRow
open CenteredGreenTail CenteredGreenKernel CenteredGreenRowBound GreenTraceShift LogEmbeddingScalar
set_option maxHeartbeats 1000000

noncomputable def error (α : ℝ) (ha : 1/2≤α) (j l : ℕ) : ℝ :=
  greenOp α ha (lp.single 2 l (1:ℝ)) j-1/X α (max j l)

theorem error_eq (α : ℝ) (ha : 1/2≤α) (j l : ℕ) :
    error α ha j l=G α (max j l)-1/X α (max j l) := by rw [error,greenOp_single]; rfl

theorem error_row_sum (α : ℝ) (ha : 1/2≤α) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,∀ j : ℕ,
      Summable (fun l : ℕ => |error α ha j (n+l)|) ∧
      (∑' l : ℕ, |error α ha j (n+l)|)≤64*|δ α|/(X α n)^2 := by
  have H := (centered_G_eventually α ha).and ((X_atTop α).eventually_ge_atTop 1)
  obtain ⟨n₀,Hn⟩ := eventually_atTop.mp H
  refine ⟨n₀,fun n hn j => ?_⟩
  have R := centered_scalar_row α n j (Hn n hn).2
  have HB (l : ℕ) : |error α ha j (n+l)|≤16*|δ α| * (1/(X α (max j (n+l)))^3) := by
    rw [error_eq,← div_eq_mul_one_div]
    have hh : n₀≤max j (n+l) := hn.trans ((Nat.le_add_right n l).trans (le_max_right j (n+l)))
    exact (Hn _ hh).1
  have HS := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) HB (R.1.mul_left (16*|δ α|))
  refine ⟨HS,(HS.tsum_le_tsum HB (R.1.mul_left (16*|δ α|))).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ (16*|δ α|)*(4/(X α n)^2) := mul_le_mul_of_nonneg_left R.2 (by positivity)
    _ = _ := by ring

#print axioms error_row_sum
end CenteredGreenErrorRow
