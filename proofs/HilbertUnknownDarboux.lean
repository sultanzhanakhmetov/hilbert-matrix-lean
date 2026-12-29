import HilbertOscillatingWaves
import HilbertDarbouxMatching
import DualHahnCore

open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertUnknownDarboux
open HilbertTransferMatrix HilbertDarbouxMatching HilbertRecurrenceSpan HilbertComplexSolution HilbertOscillatingWaves
set_option maxHeartbeats 1000000

noncomputable def pp (α : ℝ) (N k : ℕ) : ℝ :=
  (((N+k+1:ℕ):ℝ)+1)*(((N+k+1:ℕ):ℝ)+α)
noncomputable def mm (α : ℝ) (N k : ℕ) : ℝ :=
  (((N+k+1:ℕ):ℝ))*(((N+k+1:ℕ):ℝ)+α-1)
noncomputable def rr (α a : ℝ) (N k : ℕ) : ℂ :=
  ((pp α N k:ℂ)+(mm α N k:ℂ)-(lam a:ℂ))/(pp α N k:ℂ)
noncomputable def ss (α : ℝ) (N k : ℕ) : ℂ :=
  -(mm α N k:ℂ)/(pp α N k:ℂ)

theorem recurrence_convert (α a : ℝ) (hα : 0<α) (N : ℕ) (f : ℕ→ℂ)
    (h : ∀ k : ℕ,
      (pp α N k:ℂ)*(f (k+1)-f (k+2))+
      (mm α N k:ℂ)*(f (k+1)-f k)=
      (lam a:ℂ)*f (k+1)) : solves (rr α a N) (ss α N) f := by
  intro k
  have hp : 0<pp α N k := by unfold pp; positivity
  have hp' : (pp α N k:ℂ)≠0 := ofReal_ne_zero.mpr hp.ne'
  have H := h k
  unfold rr ss
  field_simp [hp']
  linear_combination -H

theorem q_solves (α a : ℝ) (hα : 0<α) (N : ℕ) :
    solves (rr α a N) (ss α N) (fun k => (DualHahnCore.q α (a^2) (N+k):ℂ)) := by
  apply recurrence_convert α a hα N
  intro k
  have H := DualHahnCore.dual_hahn_recurrence α (a^2) (N+k+1) (by omega) hα
  have E1 : N+k+1+1=N+(k+2) := by omega
  have E2 : N+k+1-1=N+k := by omega
  rw [E1,E2] at H
  have E3 : N+(k+1)=N+k+1 := by omega
  simp only [E3]
  unfold lam pp mm
  exact_mod_cast H

theorem growing_solves (α a : ℝ) (hα : 0<α) (N : ℕ) (f : ℕ→ℂ)
    (h : ∀ k : ℕ,
      (dplus ((α-1)/2) ((N:ℝ)+α/2+(k+1:ℕ)):ℂ)*(f (k+1)-f (k+2))+
      (dminus ((α-1)/2) ((N:ℝ)+α/2+(k+1:ℕ)):ℂ)*(f (k+1)-f k)=
      (lam a:ℂ)*f (k+1)) :
    solves (rr α a N) (ss α N) f := by
  apply recurrence_convert α a hα N
  intro k
  have H := h k
  have E : (N:ℝ)+α/2+(k+1:ℕ)=((N+k+1:ℕ):ℝ)+α/2 := by push_cast; ring
  rw [E] at H
  have HC := HilbertAnalytic.centered_coefficients ((N+k+1:ℕ):ℝ) α
  dsimp at HC
  unfold dplus dminus at H
  rw [← HC.1,← HC.2] at H
  exact H

theorem conj_solves (α a : ℝ) (N : ℕ) (f : ℕ→ℂ) (hf : solves (rr α a N) (ss α N) f) :
    solves (rr α a N) (ss α N) (fun k => conj (f k)) := by
  intro k
  change conj (f (k+2))=_
  rw [hf k,map_add,map_mul,map_mul]
  congr 1 <;> congr 1 <;> simp [rr,ss]

theorem unknown_tail_asymptotic (α a : ℝ) (hα : 0<α) (ha : 0<a) :
    ∃ N : ℕ, ∃ B C : ℂ,
    Tendsto (fun k : ℕ =>
      w ((N:ℝ)+α/2) k*(DualHahnCore.q α (a^2) (N+k):ℂ)-
      (B*z ((N:ℝ)+α/2) a k+C*conj (z ((N:ℝ)+α/2) a k))) atTop (𝓝 0) := by
  let σ := (α-1)/2
  obtain ⟨C,hC,H⟩ := growing_waves σ
  have ht : Tendsto (fun N : ℕ => (N:ℝ)+α/2) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have htw : Tendsto (fun b : ℝ => 2*b^(1/8:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0<(1/8:ℝ))).const_mul_atTop (by norm_num : 0<(2:ℝ))
  have HH := ht.eventually H
  have HH' := (htw.comp ht).eventually_ge_atTop |a|
  obtain ⟨N,hN,hN'⟩ := (HH.and HH').exists
  let b : ℝ := (N:ℝ)+α/2
  let f := fun k => sol b σ k a
  have hb : 0<b := by dsimp [b]; positivity
  have hfa := hN.2.2.2.1 a hN' ha.ne'
  have hf : solves (rr α a N) (ss α N) f := growing_solves α a hα N f (hN.2.2.2.2 a hN')
  have hfc := conj_solves α a N f hf
  have hind := wave_independent b a hb ha f hfa
  have hdet := determinant_nonzero _ _ _ _ hf hfc hind
  obtain ⟨B,C,heq⟩ := solves_span _ _ _ _ _ hf hfc (q_solves α a hα N) hdet
  have hlin := lin_asymptotic b a f B C hfa
  simp_rw [← heq] at hlin
  exact ⟨N,B,C,hlin⟩

#print axioms recurrence_convert
#print axioms q_solves
#print axioms growing_solves
#print axioms conj_solves
#print axioms unknown_tail_asymptotic
end HilbertUnknownDarboux
