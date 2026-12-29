import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Filter Set
open scoped Topology
namespace SignedAbelWeights
set_option maxHeartbeats 1000000

noncomputable def r (N : ℕ) : ℝ := Real.exp (-1/((N:ℝ)+1))
noncomputable def x (N n : ℕ) : ℝ := (r N)^(n+1)
noncomputable def weight (N n : ℕ) : ℝ := x N n*(1-x N n)

theorem r_pos (N : ℕ) : 0<r N := Real.exp_pos _
theorem r_lt_one (N : ℕ) : r N<1 := by
  unfold r
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

theorem x_exp (N n : ℕ) : x N n=Real.exp (-((n:ℝ)+1)/((N:ℝ)+1)) := by
  unfold x r
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem x_mem (N n : ℕ) : x N n∈Icc (0:ℝ) 1 := by
  exact ⟨pow_nonneg (r_pos N).le _, pow_le_one₀ (r_pos N).le (r_lt_one N).le⟩

theorem weight_nonneg (N n : ℕ) : 0≤weight N n :=
  mul_nonneg (x_mem N n).1 (sub_nonneg.mpr (x_mem N n).2)

theorem weight_bound (N n : ℕ) : weight N n≤x N n*((n:ℝ)+1)/((N:ℝ)+1) := by
  unfold weight
  have H := Real.add_one_le_exp (-((n:ℝ)+1)/((N:ℝ)+1))
  rw [← x_exp,neg_div] at H
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (x_mem N n).1
  linarith

theorem x_summable (N : ℕ) : Summable (x N) := by
  unfold x
  simp_rw [pow_succ']
  exact (summable_geometric_of_lt_one (r_pos N).le (r_lt_one N)).mul_left _

theorem x_sum (N : ℕ) : (∑' n, x N n)=r N/(1-r N) := by
  unfold x
  simp_rw [pow_succ']
  rw [tsum_mul_left,tsum_geometric_of_lt_one (r_pos N).le (r_lt_one N)]
  rfl

theorem x_sum_bound (N : ℕ) : (∑' n, x N n)≤(N:ℝ)+1 := by
  rw [x_sum,div_le_iff₀ (sub_pos.mpr (r_lt_one N))]
  have H := Real.add_one_le_exp (1/((N:ℝ)+1))
  have E : Real.exp (1/((N:ℝ)+1))*r N=1 := by
    unfold r
    rw [← Real.exp_add,show 1/((N:ℝ)+1)+ -1/((N:ℝ)+1)=0 by ring,Real.exp_zero]
  have HH := mul_le_mul_of_nonneg_right H (r_pos N).le
  rw [E] at HH
  rw [add_mul,one_div,mul_comm (((N:ℝ)+1)⁻¹),← div_eq_mul_inv] at HH
  have HH2 : r N/((N:ℝ)+1) ≤ 1-r N := by linarith
  have HH3 := (div_le_iff₀ (show 0<(N:ℝ)+1 by positivity)).mp HH2
  linarith

theorem r_tendsto : Tendsto r atTop (𝓝[<] (1:ℝ)) := by
  apply tendsto_inf.mpr
  constructor
  · have H : Tendsto (fun N : ℕ => -1/((N:ℝ)+1)) atTop (𝓝 0) := by
      simpa [neg_div] using tendsto_one_div_add_atTop_nhds_zero_nat.neg
    simpa [r] using (Real.continuous_exp.continuousAt.tendsto.comp H)
  · exact tendsto_principal.mpr (Eventually.of_forall (r_lt_one))

theorem r_pow_tendsto (k : ℕ) (hk : 0<k) : Tendsto (fun N => r N^k) atTop (𝓝[<] (1:ℝ)) := by
  apply tendsto_inf.mpr
  constructor
  · simpa using (r_tendsto.mono_right nhdsWithin_le_nhds).pow k
  · exact tendsto_principal.mpr (Eventually.of_forall fun N => pow_lt_one₀ (r_pos N).le (r_lt_one N) hk.ne')

noncomputable def S (a : ℕ→ℝ) (N : ℕ) (f : ℝ→ℝ) : ℝ :=
  ∑' n, a n * weight N n * f (x N n)

theorem S_summable (a : ℕ→ℝ) (C D : ℝ) (hC : 0≤C) (hD : 0≤D)
    (ha : ∀ n, |a n|≤C/((n:ℝ)+1)) (N : ℕ) (f : ℝ→ℝ)
    (hf : ∀ u∈Icc (0:ℝ) 1, |f u|≤D) :
    Summable (fun n => ‖a n * weight N n * f (x N n)‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) ((x_summable N).mul_left (C*D/((N:ℝ)+1)))
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (weight_nonneg N n)]
  have HH := mul_le_mul (mul_le_mul (ha n) (weight_bound N n) (weight_nonneg N n) (by positivity))
    (hf _ (x_mem N n)) (abs_nonneg _) (mul_nonneg (by positivity) (div_nonneg (mul_nonneg (x_mem N n).1 (by positivity)) (by positivity)))
  refine HH.trans_eq ?_
  field_simp
  <;> ring

theorem S_bound (a : ℕ→ℝ) (C D : ℝ) (hC : 0≤C) (hD : 0≤D)
    (ha : ∀ n, |a n|≤C/((n:ℝ)+1)) (N : ℕ) (f : ℝ→ℝ)
    (hf : ∀ u∈Icc (0:ℝ) 1, |f u|≤D) : |S a N f|≤C*D := by
  have hs := S_summable a C D hC hD ha N f hf
  unfold S
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  have HB (n : ℕ) : ‖a n * weight N n * f (x N n)‖ ≤ C*D/((N:ℝ)+1)*x N n := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (weight_nonneg N n)]
    have HH := mul_le_mul (mul_le_mul (ha n) (weight_bound N n) (weight_nonneg N n) (by positivity))
      (hf _ (x_mem N n)) (abs_nonneg _) (mul_nonneg (by positivity) (div_nonneg (mul_nonneg (x_mem N n).1 (by positivity)) (by positivity)))
    refine HH.trans_eq ?_
    field_simp
    <;> ring
  have hh := (x_summable N).mul_left (C*D/((N:ℝ)+1))
  refine (hs.tsum_le_tsum HB hh).trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left (x_sum_bound N) (by positivity)).trans_eq ?_
  field_simp

#print axioms weight_bound
#print axioms x_sum_bound
#print axioms r_pow_tendsto
#print axioms S_bound
end SignedAbelWeights
