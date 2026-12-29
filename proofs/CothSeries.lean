import TanhTransform

open Complex Set Filter
open scoped Topology
namespace CothSeries
open TanhTransform

noncomputable def term (x : ℝ) (n : ℕ) : ℝ := 1/(((n:ℝ)+1)^2+x^2)

theorem term_summable (x : ℝ) : Summable (term x) := by
  have H := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  have H' : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := H.congr (fun n => by
    rw [abs_of_nonneg (by positivity),Real.rpow_two])
  apply Summable.of_nonneg_of_le (fun n => by unfold term; positivity) _ H'
  intro n
  unfold term
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg x])

theorem coth_integer_series (x : ℝ) (hx : x≠0) :
    Real.pi*(Real.cosh (Real.pi*x)/Real.sinh (Real.pi*x))-1/x =
      2*x*∑' n : ℕ, term x n := by
  let z : ℂ := (x:ℂ)*I
  have hz : z ∈ Complex.integerComplement := by
    rw [Complex.integerComplement.mem_iff]
    rintro ⟨n,hn⟩
    have H := congrArg Complex.im hn
    simp [z] at H
    exact hx H.symm
  have H := cot_series_rep' hz
  have hi := congrArg Complex.im H
  rw [sub_im,Complex.im_tsum (Summable_cotTerm hz)] at hi
  have hcos : cos ((Real.pi:ℂ)*z) = (Real.cosh (Real.pi*x):ℂ) := by
    dsimp [z]
    rw [show (Real.pi:ℂ)*((x:ℂ)*I)=((Real.pi*x:ℝ):ℂ)*I by push_cast; ring,
      cos_mul_I,← ofReal_cosh]
  have hsin : sin ((Real.pi:ℂ)*z) = (Real.sinh (Real.pi*x):ℂ)*I := by
    dsimp [z]
    rw [show (Real.pi:ℂ)*((x:ℂ)*I)=((Real.pi*x:ℝ):ℂ)*I by push_cast; ring,
      sin_mul_I,← ofReal_sinh]
  have hs : Real.sinh (Real.pi*x)≠0 := by
    intro h
    exact hx ((mul_eq_zero.mp (Real.sinh_eq_zero.mp h)).resolve_left Real.pi_ne_zero)
  have hci : ((Real.pi:ℂ)*cot ((Real.pi:ℂ)*z)).im =
      -Real.pi*(Real.cosh (Real.pi*x)/Real.sinh (Real.pi*x)) := by
    rw [Complex.cot,hcos,hsin]
    have Hc : (Real.cosh (Real.pi*x):ℂ)/((Real.sinh (Real.pi*x):ℂ)*I) =
        ((-(Real.cosh (Real.pi*x)/Real.sinh (Real.pi*x)):ℝ):ℂ)*I := by
      simp only [ofReal_neg,ofReal_div]
      field_simp [Complex.ofReal_ne_zero.mpr hs,Complex.I_ne_zero,Complex.I_sq]
      simp [Complex.I_sq] <;> ring
    rw [Hc]
    simp only [Complex.mul_im,Complex.mul_re,ofReal_re,ofReal_im,I_im,I_re,zero_mul,mul_zero,add_zero,zero_add,sub_zero]
    ring
  rw [hci] at hi
  have h0 : (1/z).im = -1/x := by
    rw [show z=((0:ℝ):ℂ)+(x:ℂ)*I by simp [z],inv_im_formula]
    field_simp [hx]
    <;> ring
  rw [h0] at hi
  have Hn (n : ℕ) :
      (1/(z-(n+1))+1/(z+(n+1))).im = -2*x*term x n := by
    rw [Complex.add_im]
    dsimp [z,term]
    rw [show (x:ℂ)*I-((n:ℂ)+1)=((-((n:ℝ)+1):ℝ):ℂ)+(x:ℂ)*I by push_cast; ring,
      show (x:ℂ)*I+((n:ℂ)+1)=((((n:ℝ)+1):ℝ):ℂ)+(x:ℂ)*I by push_cast; ring,
      inv_im_formula,inv_im_formula,neg_sq]
    ring
  simp_rw [Hn,tsum_mul_left] at hi
  linear_combination -hi

theorem coth_scaled (x : ℝ) (hx : x≠0) :
    (Real.pi/2)*(Real.cosh (Real.pi*x/2)/Real.sinh (Real.pi*x/2))-1/x =
      2*∑' n : ℕ, x/((2*((n:ℝ)+1))^2+x^2) := by
  have H := coth_integer_series (x/2) (by positivity)
  rw [show Real.pi*(x/2)=Real.pi*x/2 by ring] at H
  have E (n : ℕ) : term (x/2) n = 4/((2*((n:ℝ)+1))^2+x^2) := by
    unfold term
    have h1 : 0<((n:ℝ)+1)^2+(x/2)^2 := by positivity
    have h2 : 0<(2*((n:ℝ)+1))^2+x^2 := by positivity
    field_simp [h1.ne',h2.ne']
    <;> ring
  simp_rw [E,div_eq_mul_inv,tsum_mul_left] at H ⊢
  rw [show (x*2⁻¹)⁻¹=2*x⁻¹ by field_simp [hx]] at H
  linear_combination H/2

#print axioms coth_integer_series
#print axioms coth_scaled
end CothSeries
