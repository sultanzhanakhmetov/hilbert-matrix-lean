import SignedAbelWeights

open Filter Set
open scoped Topology Polynomial
namespace SignedAbelTests
open SignedAbelWeights
set_option maxHeartbeats 1000000

noncomputable def A (a : ℕ→ℝ) (r : ℝ) : ℝ := ∑' n, a n*r^(n+1)

theorem a_bound (a : ℕ→ℝ) (C : ℝ) (hC : 0≤C) (ha : ∀ n, |a n|≤C/((n:ℝ)+1)) (n : ℕ) :
    |a n|≤C := (ha n).trans (div_le_self hC (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ)≤(n:ℝ)+1))

theorem A_summable (a : ℕ→ℝ) (C : ℝ) (hC : 0≤C)
    (ha : ∀ n, |a n|≤C/((n:ℝ)+1)) {z : ℝ} (hz : 0≤z) (hz1 : z<1) :
    Summable (fun n => a n*z^(n+1)) := by
  refine Summable.of_norm_bounded (((summable_geometric_of_lt_one hz hz1).mul_left z).mul_left C) (fun n => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hz _),pow_succ']
  exact mul_le_mul_of_nonneg_right (a_bound a C hC ha n) (by positivity)

theorem continuous_bound (f : ℝ→ℝ) (hf : ContinuousOn f (Icc 0 1)) :
    ∃ D≥0, ∀ u∈Icc (0:ℝ) 1, |f u|≤D := by
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).bddAbove_image hf.abs
  exact ⟨max D 0,le_max_right _ _,fun u hu => (hD (mem_image_of_mem _ hu)).trans (le_max_left _ _)⟩

theorem S_monomial (a : ℕ→ℝ) (C : ℝ) (hC : 0≤C)
    (ha : ∀ n, |a n|≤C/((n:ℝ)+1)) (N k : ℕ) (c : ℝ) :
    S a N (fun z => c*z^k)=c*(A a (r N^(k+1))-A a (r N^(k+2))) := by
  have B (j : ℕ) (hj : 0<j) := A_summable a C hC ha (pow_nonneg (r_pos N).le j) (pow_lt_one₀ (r_pos N).le (r_lt_one N) hj.ne')
  have E (n : ℕ) : a n*weight N n*(c*x N n^k)=c*(a n*(r N^(k+1))^(n+1)-a n*(r N^(k+2))^(n+1)) := by
    unfold weight x
    rw [← pow_mul (r N) (k+1),← pow_mul (r N) (k+2),mul_comm (k+1) (n+1),mul_comm (k+2) (n+1),pow_mul,pow_mul]
    simp only [pow_succ]
    ring
  unfold S A
  simp_rw [E]
  rw [tsum_mul_left,(B (k+1) (by omega)).tsum_sub (B (k+2) (by omega))]

theorem S_add (a : ℕ→ℝ) (C : ℝ) (hC : 0≤C)
    (ha : ∀ n, |a n|≤C/((n:ℝ)+1)) (N : ℕ) (f g : ℝ→ℝ)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    S a N (fun z => f z+g z)=S a N f+S a N g := by
  obtain ⟨D,hD,Hf⟩ := continuous_bound f hf
  obtain ⟨E,hE,Hg⟩ := continuous_bound g hg
  have H1 := (S_summable a C D hC hD ha N f Hf).of_norm
  have H2 := (S_summable a C E hC hE ha N g Hg).of_norm
  unfold S
  simp_rw [mul_add]
  exact H1.tsum_add H2

theorem S_sub (a : ℕ→ℝ) (C : ℝ) (hC : 0≤C)
    (ha : ∀ n, |a n|≤C/((n:ℝ)+1)) (N : ℕ) (f g : ℝ→ℝ)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    S a N (fun z => f z-g z)=S a N f-S a N g := by
  obtain ⟨D,hD,Hf⟩ := continuous_bound f hf
  obtain ⟨E,hE,Hg⟩ := continuous_bound g hg
  have H1 := (S_summable a C D hC hD ha N f Hf).of_norm
  have H2 := (S_summable a C E hC hE ha N g Hg).of_norm
  unfold S
  simp_rw [mul_sub]
  exact H1.tsum_sub H2

theorem S_poly_tendsto (a : ℕ→ℝ) (C L : ℝ) (hC : 0≤C)
    (ha : ∀ n, |a n|≤C/((n:ℝ)+1)) (hA : Tendsto (A a) (𝓝[<] 1) (𝓝 L)) (p : ℝ[X]) :
    Tendsto (fun N => S a N (fun z => p.eval z)) atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have H := hp.add hq
    simp only [add_zero] at H
    convert H using 1
    funext N
    simp only [Polynomial.eval_add]
    exact S_add a C hC ha N _ _ p.continuous.continuousOn q.continuous.continuousOn
  | monomial k c =>
    simp_rw [Polynomial.eval_monomial,S_monomial a C hC ha]
    have H1 := hA.comp (r_pow_tendsto (k+1) (by omega))
    have H2 := hA.comp (r_pow_tendsto (k+2) (by omega))
    simpa [Function.comp_def] using (H1.sub H2).const_mul c

theorem S_continuous_tendsto (a : ℕ→ℝ) (C L : ℝ) (hC : 0≤C)
    (ha : ∀ n, |a n|≤C/((n:ℝ)+1)) (hA : Tendsto (A a) (𝓝[<] 1) (𝓝 L))
    (f : ℝ→ℝ) (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun N => S a N f) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(2*(C+1))
  have hδ : 0<δ := by unfold δ; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf δ hδ
  have H := S_poly_tendsto a C L hC ha hA p
  rw [Metric.tendsto_nhds] at H
  filter_upwards [H (ε/2) (by positivity)] with N hN
  rw [Real.dist_eq,sub_zero] at hN ⊢
  have HB := S_bound a C δ hC hδ.le ha N (fun z => f z-p.eval z)
    (fun u hu => by rw [abs_sub_comm]; exact (hp u hu).le)
  rw [S_sub a C hC ha N f _ hf p.continuous.continuousOn] at HB
  have HE : C*δ≤ε/2 := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0<(2:ℝ)*(C+1))]
    nlinarith
  calc
    _ ≤ |S a N f-S a N (fun z => p.eval z)|+|S a N (fun z => p.eval z)| := by
      have H := abs_add_le (S a N f-S a N (fun z => p.eval z)) (S a N (fun z => p.eval z))
      convert H using 1 <;> ring
    _ < ε := by linarith

#print axioms A_summable
#print axioms S_monomial
#print axioms S_poly_tendsto
#print axioms S_continuous_tendsto
end SignedAbelTests
