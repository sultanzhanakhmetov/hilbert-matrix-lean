import DualHahnCore
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.SpecificLimits.RCLike

open Filter Finset Complex
open scoped Topology
namespace HilbertPochhammer
set_option maxHeartbeats 1000000

noncomputable def rising (s : ℂ) (n : ℕ) := ∏ j∈range n,(s+j)
noncomputable def coeff (s : ℂ) (n : ℕ) := rising s n/(n.factorial:ℂ)

theorem rising_succ (s : ℂ) (n : ℕ) : rising s (n+1)=rising s n*(s+n) := by rw [rising,prod_range_succ]; rfl

theorem rising_ne_zero (s : ℂ) (hs : 0<s.re) (n : ℕ) : rising s n≠0 := by
  unfold rising
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj H
  have H' := congrArg Complex.re H
  simp at H'
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem rising_eval (s : ℂ) (n : ℕ) : (ascPochhammer ℂ n).eval s=rising s n := by
  induction n with
  | zero => simp [rising]
  | succ n ih => rw [ascPochhammer_succ_eval,ih,rising_succ]

theorem rising_pair (x : ℝ) (n : ℕ) :
    rising (1/2+(x:ℂ)*I) n*rising (1/2-(x:ℂ)*I) n=
      ((∏ j∈range n,(x^2+((j:ℝ)+1/2)^2)):ℝ) := by
  unfold rising
  rw [← prod_mul_distrib,Complex.ofReal_prod]
  apply prod_congr rfl
  intro j hj
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem rising_real (a : ℝ) (n : ℕ) :
    rising (a:ℂ) n=((∏ j∈range n,(a+(j:ℝ))):ℝ) := by
  unfold rising
  rw [Complex.ofReal_prod]
  apply prod_congr rfl
  intro j hj
  push_cast
  rfl

theorem basis_complex (α x : ℝ) (ha : 0<α) (n : ℕ) :
    (DualHahnCore.basis α (x^2) n:ℂ) =
      rising (1/2+(x:ℂ)*I) n*rising (1/2-(x:ℂ)*I) n/
      ((n.factorial:ℂ)*rising (α:ℂ) n) := by
  rw [rising_pair,rising_real,DualHahnCore.basis_product α _ ha n]
  push_cast
  rfl

theorem coeff_gammaSeq_identity (s : ℂ) (hs : 0<s.re) (n : ℕ) (hn : n≠0) :
    (n:ℂ)^(1-s)*coeff s n=(n:ℂ)/(n+s)*(GammaSeq s n)⁻¹ := by
  have hnC : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn
  have hR := rising_ne_zero s hs n
  have hsn : s+(n:ℂ)≠0 := by
    intro H
    have H' := congrArg Complex.re H
    simp at H'
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hnat : (n.factorial:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  unfold coeff GammaSeq
  rw [show (∏ j∈range (n+1),(s+(j:ℂ)))=rising s n*(s+n) from rising_succ s n]
  rw [show (n:ℂ)^(1-s)=(n:ℂ)*(n:ℂ)^(-s) by rw [sub_eq_add_neg,cpow_add _ _ hnC,cpow_one]]
  rw [cpow_neg]
  have hpow : (n:ℂ)^s≠0 := cpow_ne_zero_iff.mpr (Or.inl hnC)
  field_simp [hnC,hR,hsn,hnat,hpow,show (n:ℂ)+s≠0 by simpa [add_comm] using hsn]
  ring

theorem nat_ratio_limit (s : ℂ) : Tendsto (fun n : ℕ => (n:ℂ)/(n+s)) atTop (𝓝 1) := by
  have hreal : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ => ((n:ℂ)⁻¹)) atTop (𝓝 0) := by
    simpa [Complex.ofReal_inv,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have H : Tendsto (fun n : ℕ => (1+s*(n:ℂ)⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using ((hc.const_mul s).const_add 1).inv₀ (by simp)
  apply H.congr'
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
  have hnc : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn
  rw [show 1+s*(n:ℂ)⁻¹=((n:ℂ)+s)/n by field_simp,inv_div]

/-- Gamma-limit proof of the leading Darboux coefficient, for any positive real part.
This uses Euler's Gamma sequence, not a claimed Stirling asymptotic. -/
theorem coeff_asymptotic (s : ℂ) (hs : 0<s.re) :
    Tendsto (fun n : ℕ => (n:ℂ)^(1-s)*coeff s n) atTop (𝓝 (Gamma s)⁻¹) := by
  have hΓ : Gamma s≠0 := Complex.Gamma_ne_zero_of_re_pos hs
  have H := (nat_ratio_limit s).mul ((GammaSeq_tendsto_Gamma s).inv₀ hΓ)
  rw [one_mul] at H
  apply H.congr'
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
  exact (coeff_gammaSeq_identity s hs n hn).symm

#print axioms basis_complex
#print axioms coeff_gammaSeq_identity
#print axioms coeff_asymptotic
end HilbertPochhammer
