import DoubleSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Complex
open scoped Topology
namespace CircleDiagonal
open DoubleSeriesShift DoubleSeriesComplex
set_option maxHeartbeats 1000000

noncomputable def P : ℝ := 2*Real.pi

theorem P_pos : 0<P := by unfold P; positivity

noncomputable def e (x : ℝ) : ℂ := exp ((x:ℂ)*I)

theorem e_norm (x : ℝ) : ‖e x‖=1 := norm_exp_ofReal_mul_I _

theorem e_mul_neg (x : ℝ) : e x*e (-x)=1 := by
  unfold e
  rw [← exp_add]
  push_cast
  rw [show (x:ℂ)*I+ -(x:ℂ)*I=0 by ring,exp_zero]

noncomputable def mean (f : ℝ → ℂ) : ℂ :=
  (P:ℂ)⁻¹*∫ x in Ioc (0:ℝ) P, f x

theorem circle_character_integral (m n : ℕ) :
    (∫ x in Ioc (0:ℝ) P, e x^m*e (-x)^n)=if m=n then (P:ℂ) else 0 := by
  have E (x : ℝ) : e x^m*e (-x)^n=exp (((m:ℂ)-(n:ℂ))*I*(x:ℂ)) := by
    unfold e
    rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
    congr 1
    push_cast
    ring
  simp_rw [E]
  by_cases h : m=n
  · subst n
    simp only [sub_self,zero_mul,exp_zero,if_pos rfl]
    rw [setIntegral_const,Real.volume_real_Ioc_of_le P_pos.le,sub_zero]
    simp [Complex.real_smul]
  · rw [if_neg h,← intervalIntegral.integral_of_le P_pos.le]
    have Hneq : ((m:ℂ)-(n:ℂ))*I≠0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) I_ne_zero
    rw [integral_exp_mul_complex Hneq]
    have EP : exp (((m:ℂ)-(n:ℂ))*I*(P:ℂ))=1 := by
      unfold P
      rw [show ((m:ℂ)-(n:ℂ))*I*((2*Real.pi:ℝ):ℂ)=
        ((m:ℤ)-(n:ℤ):ℤ)*(2*(Real.pi:ℂ)*I) by push_cast; ring]
      exact exp_int_mul_two_pi_mul_I _
    rw [EP]
    simp

noncomputable def F (A : Array) (mn : ℕ×ℕ) (x : ℝ) :=
  A mn*e x^mn.1*e (-x)^mn.2

theorem F_norm (A : Array) (mn : ℕ×ℕ) (x : ℝ) : ‖F A mn x‖=‖A mn‖ := by
  unfold F
  rw [norm_mul,norm_mul,norm_pow,norm_pow,e_norm,e_norm]
  simp

theorem F_integrable (A : Array) (mn : ℕ×ℕ) : IntegrableOn (F A mn) (Ioc (0:ℝ) P) := by
  apply Integrable.mono' (integrableOn_const (C:=‖A mn‖) (μ:=volume) (s:=Ioc (0:ℝ) P) (by simp [Real.volume_Ioc]))
    ((by unfold F e; fun_prop : Continuous (F A mn)).aestronglyMeasurable)
  filter_upwards with x
  rw [F_norm]

theorem F_integral_norm_summable (A : Array) (hA : Summable fun mn => ‖A mn‖) :
    Summable (fun mn => ∫ x in Ioc (0:ℝ) P, ‖F A mn x‖) := by
  apply (hA.mul_right P).congr
  intro mn
  simp_rw [F_norm,setIntegral_const,Real.volume_real_Ioc_of_le P_pos.le,sub_zero,smul_eq_mul,mul_comm]

theorem F_integral (A : Array) (mn : ℕ×ℕ) :
    (∫ x in Ioc (0:ℝ) P, F A mn x)=if mn.1=mn.2 then A mn*(P:ℂ) else 0 := by
  have E : F A mn = fun x => A mn*(e x^mn.1*e (-x)^mn.2) := by funext x; unfold F; ring
  rw [E,integral_const_mul,circle_character_integral]
  split_ifs <;> simp

/-- Average over a circle extracts the diagonal of an absolutely summable
two-variable array. -/
theorem mean_eval (A : Array) (hA : Summable fun mn => ‖A mn‖) :
    mean (fun x => EvalC A (e x) (e (-x)))=∑' n : ℕ, A (n,n) := by
  have HI := F_integral_norm_summable A hA
  have HS : Summable (fun mn => ∫ x in Ioc (0:ℝ) P, F A mn x) :=
    Summable.of_norm_bounded HI (fun mn => norm_integral_le_integral_norm _)
  have E : (∫ x in Ioc (0:ℝ) P, EvalC A (e x) (e (-x)))=
      ∑' mn : ℕ×ℕ, ∫ x in Ioc (0:ℝ) P, F A mn x := by
    rw [integral_tsum_of_summable_integral_norm (F_integrable A) HI]
    rfl
  unfold mean
  rw [E,HS.tsum_prod]
  simp_rw [F_integral]
  have Hrow (m : ℕ) : (∑' n : ℕ, if m=n then A (m,n)*(P:ℂ) else 0)=A (m,m)*(P:ℂ) := by
    rw [tsum_eq_single m (fun n hn => by rw [if_neg (Ne.symm hn)])]
    simp
  simp_rw [Hrow,tsum_mul_right]
  have HP : (P:ℂ)≠0 := ofReal_ne_zero.mpr P_pos.ne'
  field_simp

theorem geometric_circle_norm (d : ℂ) (hd : ‖d‖<1) :
    Summable (fun mn : ℕ×ℕ => ‖d^mn.1*d^mn.2‖) := by
  simp_rw [norm_mul,norm_pow]
  exact (summable_geometric_of_lt_one (norm_nonneg d) hd).mul_of_nonneg
    (summable_geometric_of_lt_one (norm_nonneg d) hd) (fun _ => by positivity) (fun _ => by positivity)

theorem geometric_eval (d z u : ℂ) (hd : ‖d‖<1) (hz : ‖z‖≤1) (hu : ‖u‖≤1) :
    EvalC (fun mn => d^mn.1*d^mn.2) z u=(1-d*z)⁻¹*(1-d*u)⁻¹ := by
  have HS := (weighted_normC _ (geometric_circle_norm d hd) z u hz hu).of_norm
  have HH (m n : ℕ) :
      d^m*d^n*z^m*u^n=(d*z)^m*(d*u)^n := by rw [mul_pow,mul_pow]; ring
  unfold EvalC
  rw [HS.tsum_prod]
  simp_rw [HH,tsum_mul_left]
  rw [tsum_mul_right,tsum_geometric_of_norm_lt_one,tsum_geometric_of_norm_lt_one]
  · exact (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hu).trans_lt hd)
  · exact (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hd)

theorem geometric_mean (d : ℂ) (hd : ‖d‖<1) :
    mean (fun x => (1-d*e x)⁻¹*(1-d*e (-x))⁻¹)=(1-d^2)⁻¹ := by
  have H := mean_eval (fun mn => d^mn.1*d^mn.2) (geometric_circle_norm d hd)
  have E (x : ℝ) := geometric_eval d (e x) (e (-x)) hd (le_of_eq (e_norm x)) (le_of_eq (e_norm (-x)))
  simp_rw [E] at H
  rw [H]
  simp_rw [← pow_add,show ∀ n : ℕ, n+n=2*n by omega,pow_mul]
  exact tsum_geometric_of_norm_lt_one (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hd (by norm_num))

#print axioms circle_character_integral
#print axioms mean_eval
#print axioms geometric_eval
#print axioms geometric_mean
end CircleDiagonal
