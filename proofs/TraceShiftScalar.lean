import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
namespace TraceShiftScalar

noncomputable def d (α : ℝ) (k : ℕ) : ℝ := ((k:ℝ)+1)*((k:ℝ)+α)
noncomputable def diff (α : ℝ) (k : ℕ) : ℝ := 1/d α k-1/d (1/2) k
noncomputable def traceTerm (α : ℝ) (k : ℕ) : ℝ := 1/((k:ℝ)+α)-1/((k:ℝ)+1/2)

theorem traceTerm_eq (α : ℝ) (ha : 1/2≤α) (k : ℕ) :
    ((k:ℝ)+1)*diff α k = traceTerm α k := by
  unfold diff d traceTerm
  field_simp [show (k:ℝ)+1≠0 by positivity,show (k:ℝ)+α≠0 by positivity,show (k:ℝ)+1/2≠0 by positivity]
  <;> ring

theorem traceTerm_nonpos (α : ℝ) (ha : 1/2≤α) (k : ℕ) :
    traceTerm α k≤0 := by
  unfold traceTerm
  apply sub_nonpos.mpr
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  linarith

theorem traceTerm_abs (α : ℝ) (ha : 1/2≤α) (k : ℕ) :
    |traceTerm α k|=(α-1/2)/(((k:ℝ)+α)*((k:ℝ)+1/2)) := by
  rw [abs_of_nonpos (traceTerm_nonpos α ha k)]
  unfold traceTerm
  field_simp [show (k:ℝ)+α≠0 by positivity,show (k:ℝ)+1/2≠0 by positivity]
  <;> ring

theorem summable_traceTerm_abs (α : ℝ) (ha : 1/2≤α) :
    Summable (fun k => |traceTerm α k|) := by
  have H := (Real.summable_one_div_nat_add_rpow (1/2) 2).mpr (by norm_num)
  have H' : Summable (fun k : ℕ => 1/((k:ℝ)+1/2)^2) := H.congr (fun k => by
    rw [abs_of_nonneg (by positivity),Real.rpow_two])
  apply Summable.of_nonneg_of_le (fun k => abs_nonneg _) _ (H'.mul_left (α-1/2))
  intro k
  rw [traceTerm_abs α ha k]
  have Hden : ((k:ℝ)+1/2)^2 ≤ ((k:ℝ)+α)*((k:ℝ)+1/2) := by
    nlinarith [mul_nonneg (show 0≤α-1/2 by linarith) (show 0≤(k:ℝ)+1/2 by positivity)]
  exact (div_le_div_of_nonneg_left (by linarith) (by positivity) Hden).trans_eq (by ring)

theorem summable_rankOne_weights (α : ℝ) (ha : 1/2≤α) :
    Summable (fun k : ℕ => ((k:ℝ)+1)*|diff α k|) := by
  have H := summable_traceTerm_abs α ha
  apply H.congr
  intro k
  rw [← traceTerm_eq α ha k,abs_mul,abs_of_nonneg (by positivity)]

theorem summable_traceTerm (α : ℝ) (ha : 1/2≤α) : Summable (traceTerm α) := by
  exact (by simpa [Real.norm_eq_abs] using summable_traceTerm_abs α ha : Summable (fun k => ‖traceTerm α k‖)).of_norm

theorem trace_shift_kernel (α : ℝ) (ha : 1/2≤α) :
    (∑' k : ℕ, traceTerm α k) =
      ∫ t in Ioi (0:ℝ), (Real.exp (-α*t)-Real.exp (-t/2))/(1-Real.exp (-t)) := by
  let F : ℕ → ℝ → ℝ := fun k t => Real.exp (-(α+k)*t)-Real.exp (-((k:ℝ)+1/2)*t)
  have hp (k : ℕ) : 0<α+(k:ℝ) := by positivity
  have hi (k : ℕ) : IntegrableOn (F k) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (show -(α+k)<0 by linarith [hp k]) 0).sub
      (integrableOn_exp_mul_Ioi (show -((k:ℝ)+1/2)<0 by linarith [show 0≤(k:ℝ) by positivity]) 0)
  have hneg (k : ℕ) (t : ℝ) (ht : 0<t) : F k t≤0 := by
    dsimp [F]
    apply sub_nonpos.mpr
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ht.le (show 0≤α-1/2 by linarith)]
  have Hval (k : ℕ) : (∫ t in Ioi (0:ℝ), F k t)=traceTerm α k := by
    dsimp [F]
    rw [integral_sub (integrableOn_exp_mul_Ioi (show -(α+k)<0 by linarith [hp k]) 0)
      (integrableOn_exp_mul_Ioi (show -((k:ℝ)+1/2)<0 by linarith [show 0≤(k:ℝ) by positivity]) 0),integral_exp_mul_Ioi (show -(α+(k:ℝ))<0 by linarith [hp k]) 0,integral_exp_mul_Ioi (show -((k:ℝ)+1/2)<0 by linarith [show 0≤(k:ℝ) by positivity]) 0]
    unfold traceTerm
    simp only [mul_zero,Real.exp_zero]
    field_simp [show (k:ℝ)+α≠0 by positivity,show α+(k:ℝ)≠0 by positivity,show (k:ℝ)+1/2≠0 by positivity,show -((k:ℝ)+1/2)≠0 by linarith [show 0≤(k:ℝ) by positivity],show -(α+(k:ℝ))≠0 by linarith [hp k]]
    <;> ring
  have Hnorm (k : ℕ) : (∫ t in Ioi (0:ℝ), ‖F k t‖)=|traceTerm α k| := by
    rw [abs_of_nonpos (traceTerm_nonpos α ha k),← Hval k,← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonpos (hneg k t ht)]
  have hs : Summable (fun k => ∫ t in Ioi (0:ℝ), ‖F k t‖) := by
    simp_rw [Hnorm]
    exact summable_traceTerm_abs α ha
  have H := integral_tsum_of_summable_integral_norm hi hs
  simp_rw [Hval] at H
  rw [H]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0<t := ht
  have hq : ‖Real.exp (-t)‖<1 := by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]; linarith
  have HF (k : ℕ) : F k t = (Real.exp (-α*t)-Real.exp (-t/2))*(Real.exp (-t))^k := by
    dsimp [F]
    rw [← Real.exp_nat_mul,mul_sub_right_distrib,← Real.exp_add,← Real.exp_add]
    congr 2 <;> ring
  simp_rw [HF,tsum_mul_left,tsum_geometric_of_norm_lt_one hq]
  ring

#print axioms traceTerm_abs
#print axioms summable_rankOne_weights
#print axioms trace_shift_kernel
end TraceShiftScalar
