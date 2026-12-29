import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open Set Filter
open scoped Topology
namespace CentralBinomialSeries
set_option maxHeartbeats 1000000

noncomputable def b (n : ℕ) : ℝ := (n.centralBinom:ℝ)/4^n

theorem b_zero : b 0=1 := by norm_num [b,Nat.centralBinom_zero]

theorem b_nonneg (n : ℕ) : 0≤b n := by unfold b; positivity

theorem b_rec (n : ℕ) : ((n:ℝ)+1)*b (n+1)=((n:ℝ)+1/2)*b n := by
  have H := Nat.succ_mul_centralBinom_succ n
  have HR : ((n:ℝ)+1)*((n+1).centralBinom:ℝ)=2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ) := by exact_mod_cast H
  unfold b
  rw [pow_succ]
  field_simp
  linear_combination 2*HR

theorem b_le_one (n : ℕ) : b n≤1 := by
  induction n with
  | zero => simp [b_zero]
  | succ n ih =>
    have H := b_rec n
    have H' := mul_le_mul_of_nonneg_left ih (show 0≤(n:ℝ)+1/2 by positivity)
    have E : ((n:ℝ)+1)*b (n+1)≤((n:ℝ)+1)*1 := by linarith
    exact le_of_mul_le_mul_left E (by positivity : 0<(n:ℝ)+1)

noncomputable def T (r : ℝ) := ∑' n : ℕ, b n*r^n
noncomputable def D (r : ℝ) := ∑' n : ℕ, ((n:ℝ)+1)*b (n+1)*r^n

theorem T_summable (r : ℝ) (hr : |r|<1) : Summable (fun n : ℕ => b n*r^n) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg r) hr)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (b_nonneg n),abs_pow]
  exact mul_le_of_le_one_left (by positivity) (b_le_one n)

theorem D_majorant_summable (r : ℝ) (hr : |r|<1) :
    Summable (fun n : ℕ => ((n:ℝ)+1)*|r|^n) := by
  have H := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖|r|‖<1 by simpa [Real.norm_eq_abs] using hr)
  have H' := summable_geometric_of_lt_one (abs_nonneg r) hr
  apply (H.add H').congr
  intro n
  simp only [pow_one]
  ring

theorem D_summable (r : ℝ) (hr : |r|<1) : Summable (fun n : ℕ => ((n:ℝ)+1)*b (n+1)*r^n) := by
  apply Summable.of_norm_bounded (D_majorant_summable r hr)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1),abs_of_nonneg (b_nonneg _),abs_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (b_le_one _)) (by positivity)

theorem T_derivative (r : ℝ) (hr : |r|<1) : HasDerivAt T (D r) r := by
  obtain ⟨q,hq,hq'⟩ : ∃ q : ℝ, |r|<q ∧ q<1 := exists_between hr
  have hq0 : 0<q := (abs_nonneg r).trans_lt hq
  let g := fun (n : ℕ) (y : ℝ) => b (n+1)*y^(n+1)
  let g' := fun (n : ℕ) (y : ℝ) => ((n:ℝ)+1)*b (n+1)*y^n
  let u := fun n : ℕ => ((n:ℝ)+1)*|q|^n
  have hu : Summable u := D_majorant_summable q (by rwa [abs_of_pos hq0])
  have hg (n : ℕ) (y : ℝ) (_ : y∈Ioo (-q) q) : HasDerivAt (g n) (g' n y) y := by
    convert (((hasDerivAt_id y).pow (n+1)).const_mul (b (n+1))) using 1
    simp [g',Nat.cast_add]
    ring
  have hb (n : ℕ) (y : ℝ) (hy : y∈Ioo (-q) q) : ‖g' n y‖≤u n := by
    change ‖((n:ℝ)+1)*b (n+1)*y^n‖≤((n:ℝ)+1)*|q|^n
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1),abs_of_nonneg (b_nonneg _),abs_pow,abs_of_pos hq0]
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity : 0≤(n:ℝ)+1) (b_le_one _)) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hy.1.le,hy.2.le⟩) _) (by positivity)
  have hz0 : (0:ℝ)∈Ioo (-q) q := ⟨by linarith,hq0⟩
  have hsum0 : Summable (fun n => g n 0) := by simpa [g] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
  have H := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hb hz0 hsum0 (abs_lt.mp hq)
  have H' : HasDerivAt (fun y => 1+∑' n, g n y) (D r) r := H.const_add 1
  apply H'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hq)] with y hy
  have hy1 : |y|<1 := (abs_lt.mpr hy).trans hq'
  unfold T
  rw [(T_summable y hy1).tsum_eq_zero_add]
  simp [b_zero,g]

theorem T_ode (r : ℝ) (hr : |r|<1) : (1-r)*D r=(1/2:ℝ)*T r := by
  have HS := T_summable r hr
  have HD := D_summable r hr
  have HM : Summable (fun n : ℕ => (n:ℝ)*b n*r^n) := by
    rw [← summable_nat_add_iff 1]
    apply (HD.mul_right r).congr
    intro n
    push_cast
    rw [pow_succ]
    ring
  have EM : (∑' n : ℕ, (n:ℝ)*b n*r^n)=r*D r := by
    rw [HM.tsum_eq_zero_add]
    simp only [Nat.cast_zero,zero_mul,zero_add]
    unfold D
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    push_cast
    rw [pow_succ]
    ring
  have E : D r=(∑' n : ℕ, (n:ℝ)*b n*r^n)+(1/2:ℝ)*T r := by
    unfold D T
    rw [← tsum_mul_left,← HM.tsum_add (HS.mul_left _)]
    apply tsum_congr
    intro n
    rw [b_rec]
    ring
  rw [EM] at E
  linarith

noncomputable def H (r : ℝ) := Real.exp (-(1/2:ℝ)*Real.log (1-r))

theorem H_derivative (r : ℝ) (hr : |r|<1) :
    HasDerivAt H ((1/2)/(1-r)*H r) r := by
  have h : 0<1-r := by linarith [(abs_lt.mp hr).2]
  have A : HasDerivAt (fun y : ℝ => 1-y) (-1) r := by
    convert (hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r) using 1 <;> norm_num
  have B := ((A.log h.ne').const_mul (-(1/2:ℝ))).exp
  convert B using 1
  unfold H
  ring

theorem T_identity (r : ℝ) (hr : |r|<1) : T r=H r := by
  let f := fun y => T y/H y
  have Hpos (y : ℝ) : 0<H y := Real.exp_pos _
  have Hd (y : ℝ) (hy : |y|<1) : HasDerivAt f 0 y := by
    have E : D y=(1/2)/(1-y)*T y := by
      have EE := T_ode y hy
      field_simp [show 1-y≠0 by linarith [(abs_lt.mp hy).2]]
      linarith only [EE]
    have Hderiv := (T_derivative y hy).div (H_derivative y hy) (Hpos y).ne'
    rw [E] at Hderiv
    convert Hderiv using 1
    ring
  have hzero : T 0=1 := by
    unfold T
    rw [(T_summable 0 (by norm_num)).tsum_eq_zero_add]
    simp [b_zero]
  have HE := isOpen_Ioo.eqOn_of_deriv_eq (f:=f) (g:=fun _ : ℝ => (1:ℝ))
    (s:=Ioo (-1:ℝ) 1) isPreconnected_Ioo
    (fun y hy => (Hd y (abs_lt.mpr hy)).differentiableAt.differentiableWithinAt)
    (differentiableOn_const 1)
    (fun y hy => by rw [(Hd y (abs_lt.mpr hy)).deriv,deriv_const])
    (show (0:ℝ)∈Ioo (-1:ℝ) 1 by norm_num)
    (by simp [f,hzero,H])
  have E := HE (abs_lt.mp hr)
  change T r/H r=1 at E
  simpa using (div_eq_iff (Hpos r).ne').mp E

#print axioms b_rec
#print axioms b_le_one
#print axioms T_derivative
#print axioms T_ode
#print axioms T_identity
end CentralBinomialSeries
