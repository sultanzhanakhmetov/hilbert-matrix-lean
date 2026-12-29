import ReferenceGlobalSeries
import Mathlib.Analysis.Calculus.MeanValue

open ReferencePollaczek ReferenceGenerating ReferenceSeries ReferenceGlobalSeries
open Set Filter
open scoped Topology
namespace ReferenceGFIdentity
set_option maxHeartbeats 1000000

theorem S_derivative (x z : ℝ) (hz : |z|<1) : HasDerivAt (S x) (D x z) z := by
  obtain ⟨r,hr,hr'⟩ : ∃ r : ℝ, |z|<r ∧ r<1 := exists_between hz
  have hr0 : 0<r := (abs_nonneg z).trans_lt hr
  let g := fun (n : ℕ) (y : ℝ) => p x (n+1)*y^(n+1)
  let g' := fun (n : ℕ) (y : ℝ) => ((n:ℝ)+1)*p x (n+1)*y^n
  let u := fun n => ‖g' n r‖
  have hu : Summable u := derivative_poly_abs_summable x r (by rwa [abs_of_pos hr0])
  have hg (n : ℕ) (y : ℝ) (_ : y∈Ioo (-r) r) : HasDerivAt (g n) (g' n y) y := by
    convert (((hasDerivAt_id y).pow (n+1)).const_mul (p x (n+1))) using 1
    simp [g',Nat.cast_add]
    ring
  have hb (n : ℕ) (y : ℝ) (hy : y∈Ioo (-r) r) : ‖g' n y‖≤u n := by
    have hy' : |y|≤r := abs_le.mpr ⟨hy.1.le,hy.2.le⟩
    change ‖((n:ℝ)+1)*p x (n+1)*y^n‖≤‖((n:ℝ)+1)*p x (n+1)*r^n‖
    simp only [Real.norm_eq_abs,abs_mul,abs_pow]
    rw [abs_of_pos hr0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy' n) (by positivity)
  have hzero : (0:ℝ)∈Ioo (-r) r := ⟨by linarith,hr0⟩
  have hsum0 : Summable (fun n => g n 0) := by simpa [g] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
  have hz' : z∈Ioo (-r) r := abs_lt.mp hr
  have H := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hb hzero hsum0 hz'
  have H' : HasDerivAt (fun y => 1+∑' n, g n y) (D x z) z := H.const_add 1
  apply H'.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hz'] with y hy
  have hy1 : |y|<1 := (abs_lt.mpr hy).trans hr'
  rw [show S x y=1+∑' n, p x (n+1)*y^(n+1) by
    unfold S
    rw [(p_poly_summable x y hy1).tsum_eq_zero_add]
    simp only [p,pow_zero,mul_one]]

theorem G_pos (x z : ℝ) : 0<G x z := Real.exp_pos _

theorem S_zero (x : ℝ) : S x 0=1 := by
  rw [global_S_split x 0 (by norm_num)]
  simp

theorem ratio_derivative (x z : ℝ) (hz : |z|<1) :
    HasDerivAt (fun y => S x y/G x y) 0 z := by
  have H := (S_derivative x z hz).div (G_derivative x z) (G_pos x z).ne'
  have E : D x z=(2*x-z)/(1+z^2)*S x z := by
    have HE := global_series_ode x z hz
    field_simp
    linarith only [HE]
  rw [E] at H
  convert H using 1
  ring

/-- Exact generating series throughout the real unit interval. All
interchanges of sums and derivatives are justified by the polynomial
coefficient bound and summable geometric majorants. -/
theorem generating_identity (x z : ℝ) (hz : |z|<1) : S x z=G x z := by
  let f := fun y => S x y/G x y
  have H := isOpen_Ioo.eqOn_of_deriv_eq (f:=f) (g:=fun _ : ℝ => (1:ℝ))
    (s:=Ioo (-1:ℝ) 1) isPreconnected_Ioo
    (fun y hy => (ratio_derivative x y (abs_lt.mpr hy)).differentiableAt.differentiableWithinAt)
    (differentiableOn_const 1)
    (fun y hy => by rw [(ratio_derivative x y (abs_lt.mpr hy)).deriv,deriv_const])
    (show (0:ℝ)∈Ioo (-1:ℝ) 1 by norm_num)
    (by simp [f,S_zero,G_zero])
  have E := H (abs_lt.mp hz)
  change S x z/G x z=1 at E
  simpa using (div_eq_iff (G_pos x z).ne').mp E

#print axioms S_derivative
#print axioms ratio_derivative
#print axioms generating_identity
end ReferenceGFIdentity
