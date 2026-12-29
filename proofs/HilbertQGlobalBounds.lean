import HilbertUnknownDarboux
import HilbertBinomialPower

open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertQGlobalBounds
open HilbertUnknownDarboux HilbertDarbouxMatching HilbertWaveFrequency
set_option maxHeartbeats 1000000

theorem centered_unknown_asymptotic (α a : ℝ) (hα : 0<α) (ha : 0<a) :
    ∃ B C : ℂ,
    Tendsto (fun n : ℕ =>
      w (α/2) n*(DualHahnCore.q α (a^2) n:ℂ)-
      (B*z (α/2) a n+C*conj (z (α/2) a n))) atTop (𝓝 0) := by
  obtain ⟨N,B,C,H⟩ := unknown_tail_asymptotic α a hα ha
  refine ⟨B,C,(tendsto_add_atTop_iff_nat N).1 ?_⟩
  convert H using 1
  funext k
  have E : α/2+((N+k:ℕ):ℝ)=(N:ℝ)+α/2+(k:ℝ) := by push_cast; ring
  simp only [w,z,Nat.add_comm k N,E]

theorem q_eventually_bounded (α a : ℝ) (hα : 0<α) (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      |DualHahnCore.q α (a^2) n|≤C/Real.sqrt (α/2+n) := by
  obtain ⟨B,C,H⟩ := centered_unknown_asymptotic α a hα ha
  refine ⟨1+‖B‖+‖C‖,by positivity,?_⟩
  have Hnorm := (continuous_norm.continuousAt.tendsto.comp H)
  simp only [norm_zero] at Hnorm
  filter_upwards [(tendsto_order.mp Hnorm).2 1 zero_lt_one] with n hn
  have hs : 0<Real.sqrt (α/2+n) := Real.sqrt_pos.2 (by positivity)
  apply (le_div_iff₀ hs).2
  have hz : ‖z (α/2) a n‖=1 := by
    unfold z phase
    rw [norm_exp]
    simp
  have HH := norm_add_le (w (α/2) n*(DualHahnCore.q α (a^2) n:ℂ)-
    (B*z (α/2) a n+C*conj (z (α/2) a n))) (B*z (α/2) a n+C*conj (z (α/2) a n))
  rw [sub_add_cancel] at HH
  have HE := norm_add_le (B*z (α/2) a n) (C*conj (z (α/2) a n))
  rw [norm_mul,norm_mul,norm_conj,hz,mul_one,mul_one] at HE
  rw [norm_mul] at HH
  simp only [w,norm_real,Real.norm_eq_abs,abs_of_pos hs] at HH
  dsimp only [Function.comp_apply,w] at hn
  nlinarith

theorem q_bound (α a : ℝ) (hα : 0<α) (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, |DualHahnCore.q α (a^2) n|≤C := by
  obtain ⟨C,hC,H⟩ := q_eventually_bounded α a hα ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 (H.and (eventually_ge_atTop 1))
  let M := C+∑ n ∈ Finset.range N, |DualHahnCore.q α (a^2) n|
  have hS : 0≤∑ n ∈ Finset.range N, |DualHahnCore.q α (a^2) n| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨M,by dsimp [M]; linarith,fun n=>?_⟩
  by_cases hn : N≤n
  · have H' := hN n hn
    have hroot : 1≤Real.sqrt (α/2+n) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by
      have Hn : (1:ℝ)≤n := by exact_mod_cast H'.2
      norm_num; linarith)
    have hdiv : C/Real.sqrt (α/2+n)≤C := div_le_self hC.le hroot
    exact H'.1.trans (hdiv.trans (by dsimp [M]; linarith))
  · have hm : n∈Finset.range N := Finset.mem_range.2 (by omega)
    have H' := Finset.single_le_sum (f:=fun n=>|DualHahnCore.q α (a^2) n|)
      (fun i hi=>abs_nonneg _) hm
    dsimp [M]
    linarith

#print axioms centered_unknown_asymptotic
#print axioms q_eventually_bounded
#print axioms q_bound
end HilbertQGlobalBounds
