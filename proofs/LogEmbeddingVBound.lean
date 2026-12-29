import LogEmbeddingVPair

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace LogEmbeddingVBound
open LogEmbeddingVPair LogEmbeddingHilbert LogEmbeddingFunctional
set_option maxHeartbeats 1000000

theorem v_nonneg_all (a t : ℝ) : 0≤HilbertStatement.v a t := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · rw [← FourierPair.v_even a t]
    exact HilbertStatement.v_nonneg a (-t) (by linarith)
  · simp [HilbertStatement.v,HilbertStatement.v0,HilbertStatement.exponent]
    nlinarith [sq_nonneg a]
  · exact HilbertStatement.v_nonneg a t h

theorem v_bdd (a t : ℝ) : ‖HilbertStatement.v a t‖≤8+a^2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (v_nonneg_all a t)]
  have H : HilbertStatement.v a t=HilbertStatement.v a |t| := by
    by_cases ht : 0≤t
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg (lt_of_not_ge ht),FourierPair.v_even]
  rw [H]
  rcases eq_or_lt_of_le (abs_nonneg t) with ht|ht
  · rw [← ht]
    simp [HilbertStatement.v,HilbertStatement.v0,HilbertStatement.exponent]
    nlinarith [sq_nonneg a]
  · by_cases H : |t|≤1
    · linarith [HilbertStatement.v_small_bound a |t| ht H]
    · have Ht : 1≤|t| := by linarith
      have HE := Real.exp_le_one_iff.mpr (show -|t|≤0 by linarith)
      nlinarith [HilbertStatement.v_tail_bound a |t| Ht,sq_nonneg a]

theorem convV_bound (a : ℝ) (x : ℝ→ℝ) (hx : Integrable x) (t : ℝ) :
    ‖convV a x t‖≤(8+a^2)*(∫ u, ‖x u‖) := by
  unfold convV
  have HI := (hx.norm.comp_sub_left t).const_mul (8+a^2)
  calc
    _ ≤ ∫ u : ℝ, ‖HilbertStatement.v a u*x (t-u)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, (8+a^2)*‖x (t-u)‖ := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall (fun _ => norm_nonneg _)
      · exact HI
      · filter_upwards with u
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (v_bdd a u) (norm_nonneg _)
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact integral_sub_left_eq_self (fun u => ‖x u‖) volume t

theorem convV_memLp (a : ℝ) (x : ℝ→ℝ) (hx : Integrable x) :
    MemLp (convV a x) 2 volume := by
  have HI := convV_integrable a x hx
  rw [memLp_two_iff_integrable_sq HI.aestronglyMeasurable]
  simpa [pow_two] using HI.bdd_mul HI.aestronglyMeasurable
    ⟨_,convV_bound a x hx⟩

theorem v_memLp (a : ℝ) : MemLp (HilbertStatement.v a) 2 volume := by
  have HI := FourierPair.v_integrable a
  rw [memLp_two_iff_integrable_sq HI.aestronglyMeasurable]
  simpa [pow_two] using HI.bdd_mul HI.aestronglyMeasurable ⟨_,v_bdd a⟩

theorem v_row_memLp (a t : ℝ) : MemLp (fun u => HilbertStatement.v a (t-u)) 2 volume := by
  have HI := FourierPair.v_integrable a
  rw [memLp_two_iff_integrable_sq (HI.comp_sub_left t).aestronglyMeasurable]
  exact ((memLp_two_iff_integrable_sq HI.aestronglyMeasurable).mp (v_memLp a)).comp_sub_left t

#print axioms v_bdd
#print axioms convV_bound
#print axioms convV_memLp
#print axioms v_row_memLp
end LogEmbeddingVBound
