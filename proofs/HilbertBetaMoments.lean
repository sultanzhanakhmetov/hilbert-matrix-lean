import HilbertPochhammer
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Set Finset MeasureTheory Complex
open scoped Topology
namespace HilbertBetaMoments
open HilbertPochhammer
set_option maxHeartbeats 1000000

theorem gamma_shift (s : ℂ) (hs : 0<s.re) (n : ℕ) :
    Gamma (s+n)=rising s n*Gamma s := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,Gamma_add_one _ (by
      intro H; have E := congrArg Complex.re H; simp at E; linarith [Nat.cast_nonneg (α:=ℝ) n]),
      ih,rising_succ]
    ring

noncomputable def betaWeight (t v : ℂ) (x : ℝ) := (x:ℂ)^(t-1)*(1-(x:ℂ))^(v-1)

theorem betaWeight_integrable (t v : ℂ) (ht : 0<t.re) (hv : 0<v.re) :
    IntegrableOn (betaWeight t v) (Ioo (0:ℝ) 1) := by
  have H := betaIntegral_convergent ht hv
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le] at H
  · exact H.mono_set Ioo_subset_Ioc_self
  · norm_num

theorem betaWeight_integral (t v : ℂ) :
    (∫ x in Ioo (0:ℝ) 1,betaWeight t v x)=betaIntegral t v := by
  unfold betaIntegral betaWeight
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_Ioc_eq_integral_Ioo]

theorem beta_moment_shift (t v : ℂ) (ht : 0<t.re) (hv : 0<v.re) (n : ℕ) :
    betaIntegral (t+n) v=(rising t n/rising (t+v) n)*betaIntegral t v := by
  have htn : 0<(t+(n:ℂ)).re := by simp; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have htv : 0<(t+v).re := by simp; linarith
  rw [betaIntegral_eq_Gamma_mul_div _ _ htn hv,
      betaIntegral_eq_Gamma_mul_div _ _ ht hv,
      gamma_shift t ht n,
      show t+(n:ℂ)+v=t+v+n by ring,
      gamma_shift (t+v) htv n]
  have hR := rising_ne_zero (t+v) htv n
  have hG := Gamma_ne_zero_of_re_pos htv
  field_simp [hR,hG]

theorem beta_moment_integral (t v : ℂ) (ht : 0<t.re) (hv : 0<v.re) (n : ℕ) :
    (∫ x in Ioo (0:ℝ) 1, (x:ℂ)^n*betaWeight t v x) =
      (rising t n/rising (t+v) n)*betaIntegral t v := by
  rw [← beta_moment_shift t v ht hv n,← betaWeight_integral]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have hxC : (x:ℂ)≠0 := ofReal_ne_zero.mpr hx.1.ne'
  unfold betaWeight
  dsimp
  rw [← mul_assoc,← cpow_natCast,← cpow_add _ _ hxC]
  congr 2
  ring

#print axioms gamma_shift
#print axioms beta_moment_shift
#print axioms beta_moment_integral
end HilbertBetaMoments
