import HilbertScaledCutoff
open Filter Set Finset
open scoped Topology
namespace HilbertScaledCutoff5
open HilbertScaledCutoff HilbertLocalProduct HilbertFlatTaylorDerivatives
set_option maxHeartbeats 1500000

theorem bump_deriv_bound5 : ∃ M>0, ∀ j≤5,∀ t∈Icc (0:ℝ) 1, |iteratedDeriv j bump t|≤M := by
  have H (j : ℕ) : ∃ M : ℝ, ∀ t∈Icc (0:ℝ) 1, ‖iteratedDeriv j bump t‖≤M := by
    exact isCompact_Icc.exists_bound_of_continuousOn ((bump_smooth j).continuous_iteratedDeriv' j).continuousOn
  choose M HM using H
  let B := 1+∑ j∈range 6,|M j|
  refine ⟨B,by dsimp [B];positivity,?_⟩
  intro j hj t ht
  have E:=Finset.single_le_sum (f:=fun j=>|M j|) (fun j _=>abs_nonneg _) (show j∈range 6 from mem_range.mpr (by omega))
  have Ht:=HM j t ht
  rw [Real.norm_eq_abs] at Ht
  dsimp [B]
  linarith [le_abs_self (M j)]
theorem cutoff_bound5 (ρ : ℝ) (hρ : 0<ρ) (hρ1 : ρ≤1) (M : ℝ) (hM : 0<M)
    (H : ∀ j≤5,∀ t∈Icc (0:ℝ) 1, |iteratedDeriv j bump t|≤M)
    (u : ℝ) (hu : u∈Icc (0:ℝ) ρ) (j : ℕ) (hj : j≤5) :
    |iteratedDeriv j (cutoff ρ) u|≤M*(ρ⁻¹)^5 := by
  unfold cutoff
  rw [iteratedDeriv_comp_const_mul (bump_smooth j),abs_mul,abs_of_nonneg (by positivity : 0≤(ρ⁻¹)^j)]
  have Hu : ρ⁻¹*u∈Icc (0:ℝ) 1 := by
    rw [inv_mul_eq_div]
    exact ⟨div_nonneg hu.1 hρ.le,(div_le_one hρ).2 hu.2⟩
  have Hpow : (ρ⁻¹)^j≤(ρ⁻¹)^5 := pow_le_pow_right₀ ((one_le_inv₀ hρ).2 hρ1) hj
  calc
    _ ≤ (ρ⁻¹)^j*M := mul_le_mul_of_nonneg_left (H j hj _ Hu) (by positivity)
    _ ≤ (ρ⁻¹)^5*M := mul_le_mul_of_nonneg_right Hpow hM.le
    _ = _ := mul_comm _ _

theorem omitted_rate5 (f : ℝ→ℝ) (r : ℝ) (hr : 0<r)
    (hf : ∀ n : ℕ, ContDiffOn ℝ n f (Iio r)) (hz : ∀ x≤0,f x=0)
    (hf4 : ∀ u∈Icc (0:ℝ) 4,ContDiffAt ℝ 5 f u) :
    ∃ K>0,∀ p : ℕ,∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ),∀ u∈Icc (0:ℝ) 4,∀ j≤5,
      |iteratedDeriv j (omitted f ρ) u|≤K*ρ^p := by
  obtain ⟨M,hM,HM⟩ := bump_deriv_bound5
  refine ⟨32*M,by positivity,?_⟩
  intro p
  have H0 := derivative_flat_uniform f r hr 0 (p+5) (hf _) hz
  have H1 := derivative_flat_uniform f r hr 1 (p+5) (hf _) hz
  have H2 := derivative_flat_uniform f r hr 2 (p+5) (hf _) hz
  have H3 := derivative_flat_uniform f r hr 3 (p+5) (hf _) hz
  have H4 := derivative_flat_uniform f r hr 4 (p+5) (hf _) hz
  have H5 := derivative_flat_uniform f r hr 5 (p+5) (hf _) hz
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1)),H0,H1,H2,H3,H4,H5] with ρ hρ hρ1 H0' H1' H2' H3' H4' H5'
  have hp0 : 0<ρ := hρ
  have hp1 : ρ≤1 := le_of_lt (show ρ<1 from hρ1)
  intro u hu j hj
  by_cases h : ρ<u
  · rw [omitted_at_zero_outside f ρ u hp0 h j,abs_zero]; positivity
  · have Hu : u∈Icc (0:ℝ) ρ := ⟨hu.1,le_of_not_gt h⟩
    have Hf : ContDiffAt ℝ j f u := (hf4 u hu).of_le (by exact_mod_cast hj)
    have Hg := (cutoff_smooth ρ j).contDiffAt (x:=u)
    have Hfb : ∀ i≤j, ‖iteratedDeriv i f u‖≤ρ^(p+5) := by
      intro i hi
      have hi3 : i≤5 := hi.trans hj
      rw [Real.norm_eq_abs]
      interval_cases i
      · exact H0' u Hu
      · exact H1' u Hu
      · exact H2' u Hu
      · exact H3' u Hu
      · exact H4' u Hu
      · exact H5' u Hu
    have Hgb : ∀ i≤j, ‖iteratedDeriv i (cutoff ρ) u‖≤M*(ρ⁻¹)^5 := by
      intro i hi
      rw [Real.norm_eq_abs]
      exact cutoff_bound5 ρ hp0 hp1 M hM HM u Hu i (hi.trans hj)
    have HB := local_mul_deriv_bound f (cutoff ρ) u j Hf Hg _ _ (by positivity) (by positivity) Hfb Hgb
    change ‖iteratedDeriv j (omitted f ρ) u‖≤_ at HB
    rw [Real.norm_eq_abs] at HB
    apply HB.trans
    have Hpow : (2:ℝ)^j≤32 := by interval_cases j <;> norm_num
    calc
      _ ≤ 32*ρ^(p+5)*(M*(ρ⁻¹)^5) := by gcongr
      _ = _ := by rw [pow_add]; field_simp [hp0.ne'] <;> ring


#print axioms bump_deriv_bound5
#print axioms cutoff_bound5
#print axioms omitted_rate5
end HilbertScaledCutoff5
