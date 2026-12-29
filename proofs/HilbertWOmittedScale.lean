import HilbertWOmittedBound
open Filter Set Finset
open scoped Topology
namespace HilbertWOmittedScale
open HilbertWOmittedBound HilbertWFlat HilbertWeightedCutoff HilbertWeightConjugation HilbertScaledCutoff GreenSmoothFunctional GreenSmoothSymbol
set_option maxHeartbeats 1000000

noncomputable def ρ (n : ℕ) : ℝ := ((n:ℝ)^(1/4:ℝ)+1/4)⁻¹

theorem ρ_pos (n : ℕ) : 0<ρ n := by unfold ρ; positivity

theorem ρ_tendsto : Tendsto ρ atTop (𝓝[>] (0:ℝ)) := by
  have H := (tendsto_rpow_atTop (by norm_num : 0<(1/4:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have H' := tendsto_atTop_add_const_right atTop (1/4:ℝ) H
  have H0 := tendsto_inv_atTop_zero.comp H'
  apply tendsto_nhdsWithin_iff.2
  refine ⟨H0,Eventually.of_forall (fun n => ρ_pos n)⟩

theorem ρ_four (n : ℕ) (hn : 0<n) : (ρ n)^4≤(n:ℝ)⁻¹ := by
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have HR : 0<(n:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos hnR _
  have H : ρ n≤((n:ℝ)^(1/4:ℝ))⁻¹ := by
    unfold ρ
    exact inv_anti₀ HR (by linarith)
  have HH := pow_le_pow_left₀ (ρ_pos n).le H 4
  apply HH.trans_eq
  rw [inv_pow,← Real.rpow_natCast,← Real.rpow_mul hnR.le]
  norm_num

theorem ρ_power (n : ℕ) (hn : 0<n) (p : ℕ) : (ρ n)^(4*p)≤((n:ℝ)⁻¹)^p := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (ρ_pos n).le 4) (ρ_four n hn) p

theorem omit_zero_low (n : ℕ) (x : ℝ) (hx : |x|≤(n:ℝ)^(1/8:ℝ)) :
    cutoff (ρ n) (res x)=0 := by
  apply cutoff_zero _ _ (ρ_pos n)
  unfold ρ res
  apply inv_anti₀ (by positivity)
  have H := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have E : ((n:ℝ)^(1/8:ℝ))^2=(n:ℝ)^(1/4:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)];norm_num
  rw [sq_abs,E] at H
  linarith

theorem omit_one_high (n : ℕ) (hn : 1≤n) (x : ℝ) (hx : 2*(n:ℝ)^(1/8:ℝ)≤|x|) :
    cutoff (ρ n) (res x)=1 := by
  apply cutoff_one _ _ (ρ_pos n)
  unfold ρ res
  have H : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have Hn : 1≤(n:ℝ)^(1/4:ℝ) := Real.one_le_rpow H (by norm_num)
  have HH := pow_le_pow_left₀ (by positivity : 0≤2*(n:ℝ)^(1/8:ℝ)) hx 2
  have E2 : ((n:ℝ)^(1/8:ℝ))^2=(n:ℝ)^(1/4:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)];norm_num
  rw [mul_pow,sq_abs,E2] at HH
  norm_num at HH
  have E : (2*((n:ℝ)^(1/4:ℝ)+1/4))⁻¹=((n:ℝ)^(1/4:ℝ)+1/4)⁻¹/2 := by rw [mul_inv_rev];ring
  rw [← E]
  apply inv_anti₀ (by positivity)
  linarith

theorem omitted_ops_n_rate (α a : ℝ) (hα : 1/2≤α) (ha : 0<a) :
    ∃ K>0,∀ p : ℕ,∀ᶠ n : ℕ in atTop,
      ‖smoothOp α hα (Uomit a (ρ n))‖≤K*((n:ℝ)⁻¹)^p ∧
      ∀ b L : ℝ,∀ hL : 0≤L,
      ‖(1+P α b L hL)*smoothOp α hα (Uomit a (ρ n))*invW α b L hL‖≤K*((n:ℝ)⁻¹)^p := by
  obtain ⟨K,hK,H⟩ := omitted_ops_rate α a hα ha
  refine ⟨K,hK,?_⟩
  intro p
  filter_upwards [ρ_tendsto.eventually (H (4*p)),eventually_gt_atTop (0:ℕ)] with n Hn hn
  have Hb := mul_le_mul_of_nonneg_left (ρ_power n hn p) hK.le
  exact ⟨Hn.1.trans Hb,fun b L hL=>(Hn.2 b L hL).trans Hb⟩

#print axioms ρ_tendsto
#print axioms omit_zero_low
#print axioms omit_one_high
#print axioms omitted_ops_n_rate
end HilbertWOmittedScale
