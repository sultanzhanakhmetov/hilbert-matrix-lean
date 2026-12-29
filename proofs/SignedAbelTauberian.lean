import SignedAbelCutoff

open Filter Set
open scoped Topology
namespace SignedAbelTauberian
open SignedAbelWeights SignedAbelTests SignedAbelCutoff
set_option maxHeartbeats 1000000

noncomputable def l (η : ℝ) := Real.exp (-(1+η))
noncomputable def h (η : ℝ) := Real.exp (-(1-η))
noncomputable def err (a : ℕ→ℝ) (η : ℝ) (N n : ℕ) : ℝ :=
  a n * ((if n<N+1 then 1 else 0)-clip (l η) (h η) (x N n))

theorem l_pos (η : ℝ) : 0<l η := Real.exp_pos _
theorem l_lt_h (η : ℝ) (hη : 0<η) : l η<h η := by
  unfold l h
  rw [Real.exp_lt_exp]
  linarith
theorem h_lt_one (η : ℝ) (hη : η<1/2) : h η<1 := by
  unfold h
  rw [Real.exp_lt_one_iff]
  linarith

theorem err_support (a : ℕ→ℝ) (η : ℝ) (hη : 0<η) (N n : ℕ)
    (hn : n∉band η N) : err a η N n=0 := by
  by_cases hlow : (n:ℝ)+1≤(1-η)*((N:ℝ)+1)
  · have HU : h η≤x N n := by
      rw [x_exp,h,Real.exp_le_exp]
      apply (le_div_iff₀ (show 0<(N:ℝ)+1 by positivity)).mpr
      linarith
    have Hn : (n:ℝ)<(N:ℝ)+1 := by nlinarith
    have Hn' : n<N+1 := by exact_mod_cast Hn
    simp [err,Hn',clip_one _ _ _ (l_lt_h η hη) HU]
  · have Hhigh : (1+η)*((N:ℝ)+1)≤(n:ℝ)+1 := by
      by_contra! HH
      exact hn (band_mem η hη N n (lt_of_not_ge hlow) HH)
    have HU : x N n≤l η := by
      rw [x_exp,l,Real.exp_le_exp]
      apply (div_le_iff₀ (show 0<(N:ℝ)+1 by positivity)).mpr
      linarith
    have Hn : (N:ℝ)<(n:ℝ) := by nlinarith
    have Hn' : N<n := by exact_mod_cast Hn
    have H : ¬n<N+1 := by omega
    simp [err,H,clip_zero _ _ _ (l_lt_h η hη) HU]

theorem err_bound (a : ℕ→ℝ) (C : ℝ) (hC : 0≤C)
    (ha : ∀ n, |a n|≤C/((n:ℝ)+1)) (η : ℝ) (hη : 0<η) (hη1 : η<1/2) (N : ℕ) :
    |∑' n, err a η N n|≤4*C*η+6*C/((N:ℝ)+1) := by
  rw [tsum_eq_sum (s:=band η N) (err_support a η hη N)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have H (n : ℕ) (hn : n∈band η N) : |err a η N n|≤2*C/((N:ℝ)+1) := by
    unfold err
    rw [abs_mul]
    have HH : |(if n<N+1 then (1:ℝ) else 0)-clip (l η) (h η) (x N n)|≤1 := by
      have H := clip_mem (l η) (h η) (x N n)
      rw [abs_le]
      split <;> constructor <;> linarith [H.1,H.2]
    refine (mul_le_mul_of_nonneg_left HH (abs_nonneg _)).trans ?_
    rw [mul_one]
    apply (ha n).trans
    unfold band at hn
    rw [Finset.mem_filter] at hn
    have Hn : ((N:ℝ)+1)/2≤(n:ℝ)+1 := by nlinarith [hn.2]
    rw [div_le_div_iff₀ (by positivity : 0<(n:ℝ)+1) (by positivity : 0<(N:ℝ)+1)]
    nlinarith [mul_le_mul_of_nonneg_left Hn hC]
  calc
    _ ≤ ∑ n∈band η N, 2*C/((N:ℝ)+1) := Finset.sum_le_sum H
    _ = ((band η N).card:ℝ)*(2*C/((N:ℝ)+1)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (2*η*((N:ℝ)+1)+3)*(2*C/((N:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right (band_card η hη hη1 N) (by positivity)
    _ = _ := by field_simp <;> ring

theorem err_identity (a : ℕ→ℝ) (C : ℝ) (hC : 0≤C)
    (ha : ∀ n, |a n|≤C/((n:ℝ)+1)) (η : ℝ) (hη : 0<η) (hη1 : η<1/2) (N : ℕ) :
    (∑ n∈Finset.range (N+1), a n)-A a (r N)-S a N (test (l η) (h η)) =
      ∑' n, err a η N n := by
  let u := fun n : ℕ => if n<N+1 then a n else 0
  have Hu0 (n : ℕ) (hn : n∉Finset.range (N+1)) : u n=0 := by
    simp only [Finset.mem_range] at hn
    simp [u,hn]
  have Hu : Summable u := summable_of_ne_finset_zero Hu0
  have HuE : (∑' n, u n)=∑ n∈Finset.range (N+1), a n := by
    rw [tsum_eq_sum Hu0]
    apply Finset.sum_congr rfl
    intro n hn
    simp [u,Finset.mem_range.mp hn]
  have HA := A_summable a C hC ha (r_pos N).le (r_lt_one N)
  have HCt := test_continuous (l η) (h η) (l_pos η) (h_lt_one η hη1)
  obtain ⟨D,hD,HB⟩ := continuous_bound _ HCt.continuousOn
  have HS := (S_summable a C D hC hD ha N _ HB).of_norm
  unfold A S
  rw [← HuE,← Hu.tsum_sub HA,← (Hu.sub HA).tsum_sub HS]
  apply tsum_congr
  intro n
  unfold err weight
  rw [show a n*(x N n*(1-x N n))*test (l η) (h η) (x N n)=
      a n*(clip (l η) (h η) (x N n)-x N n) by
    rw [mul_assoc,test_identity _ _ _ (l_pos η) (l_lt_h η hη) (h_lt_one η hη1) (x_mem N n)]]
  unfold u x
  split <;> ring

/-- Signed Littlewood Tauberian theorem: Abel convergence and the
O(1/n) hypothesis imply genuine convergence of ordinary partial sums. -/
theorem signed_abel_tauberian (a : ℕ→ℝ) (C L : ℝ) (hC : 0≤C)
    (ha : ∀ n, |a n|≤C/((n:ℝ)+1)) (hA : Tendsto (A a) (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun N => ∑ n∈Finset.range (N+1), a n) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := min (1/4:ℝ) (ε/(16*(C+1)))
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hη1 : η<1/2 := (min_le_left _ _).trans_lt (by norm_num)
  have Hη : 4*C*η≤ε/4 := by
    have H := mul_le_mul_of_nonneg_left (min_le_right (1/4:ℝ) (ε/(16*(C+1)))) (show 0≤4*C by positivity)
    apply H.trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  have H1 := hA.comp r_tendsto
  have H2 := S_continuous_tendsto a C L hC ha hA _ (test_continuous _ _ (l_pos η) (h_lt_one η hη1)).continuousOn
  have H3 : Tendsto (fun N : ℕ => 6*C/((N:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (6*C)
  rw [Metric.tendsto_nhds] at H1 H2 H3
  filter_upwards [H1 (ε/4) (by positivity),H2 (ε/4) (by positivity),H3 (ε/4) (by positivity)] with N hn1 hn2 hn3
  rw [Real.dist_eq] at hn1 hn2 hn3 ⊢
  simp only [Function.comp_apply,sub_zero] at hn1 hn2 hn3
  have HE := err_bound a C hC ha η hη hη1 N
  rw [← err_identity a C hC ha η hη hη1 N] at HE
  have Habs := le_abs_self (6*C/((N:ℝ)+1))
  have HH := abs_add_le ((∑ n∈Finset.range (N+1), a n)-A a (r N)-S a N (test (l η) (h η)))
    (S a N (test (l η) (h η))+(A a (r N)-L))
  have H' := abs_add_le (S a N (test (l η) (h η))) (A a (r N)-L)
  have E : (∑ n∈Finset.range (N+1), a n)-A a (r N)-S a N (test (l η) (h η))+
      (S a N (test (l η) (h η))+(A a (r N)-L))=(∑ n∈Finset.range (N+1), a n)-L := by ring
  rw [E] at HH
  linarith

#print axioms err_support
#print axioms err_bound
#print axioms err_identity
#print axioms signed_abel_tauberian
end SignedAbelTauberian
