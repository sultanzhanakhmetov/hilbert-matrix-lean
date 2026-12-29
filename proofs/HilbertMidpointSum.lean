import HilbertLogCellPartition
import CenteredGreenRowBound
open Filter Set MeasureTheory
open scoped Topology Interval
namespace HilbertMidpointSum
open HilbertLogCellPartition HilbertMidpointGeometry
set_option maxHeartbeats 1000000

theorem cube_sum (N : ℝ) (hN : 1≤N) :
    Summable (fun l : ℕ=>1/(X N l)^3) ∧ ∑' l : ℕ,1/(X N l)^3≤4/N^2 := by
  have H := CenteredGreenRowBound.inv_cube_sum_bound (N+1/2) (by linarith)
  refine ⟨H.1,H.2.trans ?_⟩
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

theorem error_sum (N : ℝ) (hN : 1≤N) (j : ℕ) (A η : ℝ) (hA : 0≤A) (hη : 0≤η)
    (f : ℕ→ℝ)
    (Hoff : ∀ l≠j, |f l|≤A/(X N l)^3*Real.exp (-η*(t N l+|t N j-t N l|)))
    (Hdiag : |f j|≤A/(X N j)^2*Real.exp (-η*t N j)) :
    Summable f ∧ |∑' l,f l|≤5*A/N^2*Real.exp (-η*t N j) := by
  let B:=A*Real.exp (-η*t N j)
  have hB : 0≤B := by dsimp [B];positivity
  let g:=fun l:ℕ=>B/(X N l)^3+(if l=j then B/(X N j)^2 else 0)
  have Hbound (l:ℕ) : |f l|≤g l := by
    by_cases h:l=j
    · subst l
      simp only [g,if_pos rfl]
      have H := Hdiag
      have E : B/(X N j)^2=A/(X N j)^2*Real.exp (-η*t N j) := by dsimp [B];ring
      rw [← E] at H
      exact H.trans (le_add_of_nonneg_left (by unfold X; positivity))
    · simp only [g,if_neg h,add_zero]
      have E : t N j≤t N l+|t N j-t N l| := by linarith [le_abs_self (t N j-t N l)]
      have HE := Real.exp_le_exp.mpr (show -η*(t N l+|t N j-t N l|)≤ -η*t N j by nlinarith)
      refine (Hoff l h).trans ((mul_le_mul_of_nonneg_left HE (by unfold X; positivity)).trans_eq ?_)
      dsimp [B];ring
  have HS := (cube_sum N hN).1.mul_left B
  have HS' : Summable (fun l:ℕ=>B/(X N l)^3) := by simpa [div_eq_mul_inv,mul_assoc] using HS
  have Hsing : Summable (fun l:ℕ=>if l=j then B/(X N j)^2 else 0) := by
    apply summable_of_ne_finset_zero (s:={j})
    intro l hl
    simp only [Finset.mem_singleton] at hl
    simp [hl]
  have HG : Summable g := HS'.add Hsing
  have HF : Summable f := Summable.of_norm_bounded HG (fun l=>by simpa [Real.norm_eq_abs] using Hbound l)
  refine ⟨HF,(norm_tsum_le_tsum_norm HF.norm).trans ?_⟩
  simp only [Real.norm_eq_abs]
  calc
    _ ≤ ∑' l,g l := HF.norm.tsum_le_tsum (fun l=>by simpa [Real.norm_eq_abs] using Hbound l) HG
    _ = B*(∑' l : ℕ,1/(X N l)^3)+B/(X N j)^2 := by
      rw [tsum_add HS' Hsing]
      simp [div_eq_mul_inv,← mul_assoc,tsum_mul_left]
    _ ≤ B*(4/N^2)+B/N^2 := by
      apply add_le_add (mul_le_mul_of_nonneg_left (cube_sum N hN).2 hB)
      apply div_le_div_of_nonneg_left hB (by positivity)
      apply pow_le_pow_left₀ (by linarith)
      unfold X
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    _ = _ := by dsimp [B];ring

#print axioms cube_sum
#print axioms error_sum
end HilbertMidpointSum
