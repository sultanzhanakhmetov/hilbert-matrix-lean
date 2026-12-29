import HilbertJetLimitError

open Filter Set Finset
open scoped Topology
namespace HilbertTailProducts
open HilbertJetNorm HilbertJetAlgebra HilbertJetProducts HilbertJetUniform HilbertJetLimitError
set_option maxHeartbeats 1000000

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A] [CompleteSpace A] [HasSummableGeomSeries A]

def shift (E : ℕ→ℝ→A) (k : ℕ) := fun n => E (k+n)

noncomputable def tailProduct (D : ℕ→ℝ→A) (k : ℕ) : ℝ→A :=
  prefLimit (invDefects (shift D k)) 0

theorem pref_shift (E : ℕ→ℝ→A) (k n : ℕ) :
    pref (shift E k) (n+1)=(1+E k)*pref (shift E (k+1)) n := by
  induction n with
  | zero => simp [pref,shift]
  | succ n ih =>
    change pref (shift E k) (n+1)*(1+shift E k (n+1)) = (1+E k)*(pref (shift E (k+1)) n*(1+shift E (k+1) n))
    rw [ih, mul_assoc]
    congr 2
    simp [shift,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem tail_limits (D : ℕ→ℝ→A) (s : Set ℝ) (ho : IsOpen s)
    (hD : ∀ n x, x∈s → ContDiffAt ℝ 5 (D n) x) (c : ℕ→ℝ)
    (hc : ∀ n,0≤c n) (hsum : Summable c) (hsmall : ∀ n,c n≤1/2)
    (hbound : ∀ n x, x∈s → jet5 (D n) x≤c n) (k : ℕ) :
    (∀ m≤5, TendstoUniformlyOn (fun n => iteratedDeriv m (pref (invDefects (shift D k)) n))
      (iteratedDeriv m (tailProduct D k)) atTop s) ∧
    ContDiffOn ℝ 5 (tailProduct D k) s ∧
    ∀ x∈s, jet5 (tailProduct D k-1) x≤Real.exp (2*∑' n,c (k+n))-1 :=
  inverse_prod_limit (shift D k) s ho (fun n x hx => hD (k+n) x hx) (fun n => c (k+n))
    (fun n => hc (k+n)) (hsum.comp_injective (by intro n m h; omega))
    (fun n => hsmall (k+n)) (fun n x hx => hbound (k+n) x hx)

theorem tailProduct_step (D : ℕ→ℝ→A) (s : Set ℝ) (ho : IsOpen s)
    (hD : ∀ n x, x∈s → ContDiffAt ℝ 5 (D n) x) (c : ℕ→ℝ)
    (hc : ∀ n,0≤c n) (hsum : Summable c) (hsmall : ∀ n,c n≤1/2)
    (hbound : ∀ n x, x∈s → jet5 (D n) x≤c n) (k : ℕ) (x : ℝ) (hx : x∈s) :
    (1+D k x)*tailProduct D k x=tailProduct D (k+1) x := by
  have Hlim (k : ℕ) : Tendsto (fun n => pref (invDefects (shift D k)) n x) atTop (𝓝 (tailProduct D k x)) := by
    simpa using ((tail_limits D s ho hD c hc hsum hsmall hbound k).1 0 (by norm_num)).tendsto_at hx
  have H1 := (Hlim k).comp (tendsto_atTop_mono (f:=fun n => n) (g:=fun n=>n+1) (fun n=>by dsimp; omega) tendsto_id)
  have H2 := (Hlim (k+1)).const_mul (inverseStep (D k) x)
  have E (n : ℕ) :
      pref (invDefects (shift D k)) (n+1) x =
      inverseStep (D k) x * pref (invDefects (shift D (k+1))) n x := by
    have H := congrArg (fun f : ℝ→A => f x) (pref_shift (invDefects D) k n)
    have E1 : shift (invDefects D) k=invDefects (shift D k) := rfl
    have E2 : shift (invDefects D) (k+1)=invDefects (shift D (k+1)) := rfl
    rw [E1,E2] at H
    change _=(1+(inverseStep (D k) x-1))*_ at H
    simpa using H
  have Ht : Tendsto (fun n => pref (invDefects (shift D k)) (n+1) x) atTop
      (𝓝 (inverseStep (D k) x*tailProduct D (k+1) x)) := by
    simpa only [E] using H2
  have Hp : tailProduct D k x=inverseStep (D k) x*tailProduct D (k+1) x := tendsto_nhds_unique H1 Ht
  rw [Hp,← mul_assoc]
  have hU := inverseStep_unit (D k) x ((hbound k x hx).trans (hsmall k))
  rw [inverseStep,Ring.mul_inverse_cancel _ hU,one_mul]

theorem tailProduct_close (D : ℕ→ℝ→A) (s : Set ℝ) (ho : IsOpen s)
    (hD : ∀ n x, x∈s → ContDiffAt ℝ 5 (D n) x) (c : ℕ→ℝ)
    (hc : ∀ n,0≤c n) (hsum : Summable c) (hsmall : ∀ n,c n≤1/2)
    (hbound : ∀ n x, x∈s → jet5 (D n) x≤c n) (x : ℝ) (hx : x∈s) :
    Tendsto (fun k => tailProduct D k x) atTop (𝓝 1) := by
  have H (k : ℕ) : ‖tailProduct D k x-1‖≤Real.exp (2*∑' n,c (k+n))-1 := by
    exact (norm_le_jet5 (tailProduct D k-1) x).trans ((tail_limits D s ho hD c hc hsum hsmall hbound k).2.2 x hx)
  have Htail : Tendsto (fun k : ℕ => ∑' n : ℕ,c (k+n)) atTop (𝓝 0) := by
    have H := hsum.hasSum.tendsto_sum_nat
    have E (k : ℕ) : (∑' n : ℕ,c (k+n))=(∑' n,c n)-(∑ i∈range k,c i) := by
      have Hs := hsum.sum_add_tsum_nat_add k
      simp_rw [Nat.add_comm _ k] at Hs
      linarith
    simp_rw [E]
    simpa using (tendsto_const_nhds (x:=∑' n,c n) (f:=atTop)).sub H
  have Hexp : Tendsto (fun k : ℕ => Real.exp (2*∑' n,c (k+n))-1) atTop (𝓝 0) := by
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp (Htail.const_mul 2)).sub_const 1
  apply tendsto_iff_dist_tendsto_zero.mpr
  have Hnorm : Tendsto (fun k => ‖tailProduct D k x-1‖) atTop (𝓝 0) :=
    squeeze_zero (fun k => norm_nonneg _) H Hexp
  simpa [dist_eq_norm] using Hnorm

#print axioms tail_limits
#print axioms tailProduct_step
#print axioms tailProduct_close
end HilbertTailProducts
