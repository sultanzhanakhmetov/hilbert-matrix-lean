import LogEmbeddingIndices

open Filter Set
open scoped Topology
namespace LogEmbeddingDominated
open InfiniteGreenCore LogEmbeddingScalar LogEmbeddingIndices
set_option maxHeartbeats 1000000

theorem G_uniform (α : ℝ) (ha : 1/2≤α) (m : ℕ) : G α m≤4/((m:ℝ)+1) := by
  have H := telescope_inf ((m:ℝ)+1) (by positivity)
  have HE : (∑' k : ℕ, 4*(1/((((m:ℝ)+1)+k)*(((m:ℝ)+1)+k+1))))=4/((m:ℝ)+1) := by
    rw [tsum_mul_left,H.tsum_eq]
    ring
  rw [← HE]
  apply (shifted_resistance_summable α ha m).tsum_le_tsum _ (H.summable.mul_left 4)
  intro k
  unfold c
  push_cast
  have h : 0≤(m:ℝ)+k := by positivity
  field_simp
  nlinarith

noncomputable def embedded (α : ℝ) (n : ℕ) (t u : ℝ) : ℝ :=
  if 1≤posIndex n t ∧ 1≤posIndex n u then kernel α n t u else 0

theorem embedded_tendsto (α : ℝ) (ha : 1/2≤α) (t u : ℝ) :
    Tendsto (fun n => embedded α n t u) atTop (𝓝 (Real.exp (-|t-u|/2))) := by
  apply (kernel_tendsto α ha t u).congr'
  filter_upwards [(posIndex_atTop t).eventually_ge_atTop 1,(posIndex_atTop u).eventually_ge_atTop 1] with n ht hu
  simp [embedded,ht,hu]

theorem cell_lb (n : ℕ) (t : ℝ) (ht : 1≤posIndex n t) :
    (idx n t:ℝ)+1≤((n:ℝ)+1)*Real.exp t := by
  have E : idx n t+1=posIndex n t := by unfold idx; omega
  have E' : (idx n t:ℝ)+1=(posIndex n t:ℝ) := by exact_mod_cast E
  rw [E']
  exact Nat.floor_le (by positivity)

theorem cell_ub (n : ℕ) (t : ℝ) (ht : 1≤posIndex n t) :
    ((n:ℝ)+1)*Real.exp t<(idx n t:ℝ)+2 := by
  have E : idx n t+1=posIndex n t := by unfold idx; omega
  have E' : (idx n t:ℝ)+1=(posIndex n t:ℝ) := by exact_mod_cast E
  have H := Nat.lt_floor_add_one (((n:ℝ)+1)*Real.exp t)
  change _<(posIndex n t:ℝ)+1 at H
  linarith

theorem idx_mono (n : ℕ) : Monotone (idx n) := by
  intro t u h
  unfold idx posIndex
  exact Nat.sub_le_sub_right (Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity))) _

theorem kernel_nonneg (α : ℝ) (ha : 1/2≤α) (n : ℕ) (t u : ℝ) : 0≤kernel α n t u :=
  div_nonneg (G_nonneg α ha _) (Real.sqrt_nonneg _)

theorem embedded_symm (α : ℝ) (n : ℕ) (t u : ℝ) : embedded α n t u=embedded α n u t := by
  unfold embedded kernel
  by_cases H : 1≤posIndex n t ∧ 1≤posIndex n u
  · rw [if_pos H,if_pos ⟨H.2,H.1⟩,max_comm,mul_comm (len (idx n t))]
  · rw [if_neg H,if_neg (fun Hf => H ⟨Hf.2,Hf.1⟩)]

theorem kernel_square_bound (α : ℝ) (ha : 1/2≤α) (n : ℕ) (t u : ℝ) (htu : u≤t)
    (ht : 1≤posIndex n t) (hu : 1≤posIndex n u) :
    (kernel α n t u)^2≤128*Real.exp (u-t) := by
  let j := idx n t
  let k := idx n u
  have hjk : k≤j := idx_mono n htu
  have Hk := cell_lb n u hu
  have Hj := cell_ub n t ht
  change (k:ℝ)+1≤((n:ℝ)+1)*Real.exp u at Hk
  change ((n:ℝ)+1)*Real.exp t<(j:ℝ)+2 at Hj
  have Hj2 : ((n:ℝ)+1)*Real.exp t≤2*((j:ℝ)+1) := by linarith
  have HR : ((k:ℝ)+1)/((j:ℝ)+1)≤2*Real.exp (u-t) := by
    rw [Real.exp_sub,← mul_div_assoc,div_le_div_iff₀ (by positivity : 0<(j:ℝ)+1) (Real.exp_pos t)]
    nlinarith [mul_le_mul_of_nonneg_right Hk (Real.exp_pos t).le,mul_le_mul_of_nonneg_left Hj2 (Real.exp_pos u).le]
  have HL := mul_le_mul (len_bounds j).1 (len_bounds k).1 (by positivity) (len_pos j).le
  have HG := pow_le_pow_left₀ (G_nonneg α ha j) (G_uniform α ha j) 2
  have Hlp : 0<len j*len k := mul_pos (len_pos j) (len_pos k)
  have HS : 0<Real.sqrt (len j*len k) := Real.sqrt_pos_of_pos Hlp
  unfold kernel
  change (G α (max j k)/Real.sqrt (len j*len k))^2≤_
  rw [max_eq_left hjk,div_pow,Real.sq_sqrt Hlp.le]
  apply (div_le_iff₀ Hlp).mpr
  refine HG.trans ?_
  have Hlen : 1/(((j:ℝ)+2)*((k:ℝ)+2))≤len j*len k := by
    simpa [one_div,mul_inv,mul_comm] using HL
  have Hrat : (4/((j:ℝ)+1))^2≤128*Real.exp (u-t)*(1/(((j:ℝ)+2)*((k:ℝ)+2))) := by
    have Hbound : ((j:ℝ)+2)*((k:ℝ)+2)≤4*((j:ℝ)+1)*((k:ℝ)+1) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) k)]
    have Hratio := (div_le_iff₀ (show 0<(j:ℝ)+1 by positivity)).mp HR
    have HH := mul_le_mul_of_nonneg_left Hbound (show 0≤(16:ℝ) by norm_num)
    have HH2 := mul_le_mul_of_nonneg_left Hratio (show 0≤64*((j:ℝ)+1) by positivity)
    rw [div_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity : 0<((j:ℝ)+1)^2) (by positivity : 0<((j:ℝ)+2)*((k:ℝ)+2))]
    nlinarith only [HH,HH2]
  exact Hrat.trans (mul_le_mul_of_nonneg_left Hlen (by positivity))

theorem embedded_bound (α : ℝ) (ha : 1/2≤α) (n : ℕ) (t u : ℝ) :
    |embedded α n t u|≤16*Real.exp (-|t-u|/2) := by
  wlog htu : u≤t generalizing t u
  · rw [embedded_symm,abs_sub_comm]
    exact this u t (le_of_not_ge htu)
  unfold embedded
  split_ifs with H
  · rw [abs_of_nonneg (kernel_nonneg α ha n t u)]
    have HH := kernel_square_bound α ha n t u htu H.1 H.2
    have Hexp : (16*Real.exp (-|t-u|/2))^2=256*Real.exp (u-t) := by
      rw [mul_pow,← Real.exp_nat_mul,abs_of_nonneg (sub_nonneg.mpr htu)]
      congr 1
      norm_num
      ring
    apply (sq_le_sq₀ (kernel_nonneg α ha n t u) (by positivity)).mp
    rw [Hexp]
    exact HH.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
  · simp
    positivity

#print axioms G_uniform
#print axioms embedded_tendsto
#print axioms embedded_bound
end LogEmbeddingDominated
