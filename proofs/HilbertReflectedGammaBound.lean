import HilbertGammaRatioPolynomial
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertReflectedGammaBound
open HilbertGammaRatioPolynomial
set_option maxHeartbeats 1000000

noncomputable def term (c k : ℝ) (z : ℂ) : ℂ :=
  Gamma ((c:ℂ)+(k:ℂ)*I*z)/Gamma ((c:ℂ)-(k:ℂ)*I*z)

noncomputable def quotient (b : ℝ) (z : ℂ) : ℂ :=
  term 0 2 z*(term (1/2) (-1) z)^2*term b (-1) z

theorem term_norm_eq (c k : ℝ) (z : ℂ) :
    ‖term c k z‖=‖Gamma (vertical (c-k*z.im) (k*z.re))/Gamma (vertical (c+k*z.im) (k*z.re))‖ := by
  have H1 : (c:ℂ)+(k:ℂ)*I*z=vertical (c-k*z.im) (k*z.re) := by
    apply Complex.ext <;> simp [vertical] <;> ring
  have H2 : (c:ℂ)-(k:ℂ)*I*z=conj (vertical (c+k*z.im) (k*z.re)) := by
    apply Complex.ext <;> simp [vertical] <;> ring
  unfold term
  rw [H1,H2,Gamma_conj,norm_div,norm_conj,← norm_div]

theorem term_bound (R C : ℝ) (n : ℕ) (hC : 0<C)
    (H : ∀ r s t : ℝ, |r|≤R → |s|≤R → 1≤|t| →
      ‖Gamma (vertical r t)/Gamma (vertical s t)‖≤C*(1+|t|)^n)
    (c k : ℝ) (z : ℂ) (hk1 : 1≤|k|) (hk2 : |k|≤2)
    (hc : |c|+2*|k|≤R) (hz1 : 1≤|z.re|) (hz2 : |z.im|≤2) :
    ‖term c k z‖≤(C*2^n)*(1+|z.re|)^n := by
  rw [term_norm_eq]
  have h1 : |c-k*z.im|≤R := by
    calc
      _ ≤ |c|+|k*z.im| := abs_sub _ _
      _ = |c|+|k| *|z.im| := by rw [abs_mul]
      _ ≤ |c|+2*|k| := by nlinarith [mul_le_mul_of_nonneg_left hz2 (abs_nonneg k)]
      _ ≤ _ := hc
  have h2 : |c+k*z.im|≤R := by
    calc
      _ ≤ |c|+|k*z.im| := abs_add_le _ _
      _ = |c|+|k| *|z.im| := by rw [abs_mul]
      _ ≤ |c|+2*|k| := by nlinarith [mul_le_mul_of_nonneg_left hz2 (abs_nonneg k)]
      _ ≤ _ := hc
  have h3 : 1≤|k*z.re| := by rw [abs_mul]; exact one_le_mul_of_one_le_of_one_le hk1 hz1
  have h4 : 1+|k*z.re|≤2*(1+|z.re|) := by rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_right hk2 (abs_nonneg z.re)]
  calc
    _ ≤ C*(1+|k*z.re|)^n := H _ _ _ h1 h2 h3
    _ ≤ C*(2*(1+|z.re|))^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 _) hC.le
    _ = _ := by rw [mul_pow];ring

theorem quotient_polynomial (b : ℝ) :
    ∃ C>0,∃ n : ℕ,∀ z : ℂ, 1≤|z.re| → |z.im|≤2 →
      ‖quotient b z‖≤C*(1+|z.re|)^n := by
  let R := |b|+5
  obtain ⟨C,hC,n,H⟩ := gamma_ratio_polynomial R (by dsimp [R]; positivity)
  let K := C*2^n
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨K^4,by positivity,4*n,?_⟩
  intro z hz1 hz2
  have H1 := term_bound R C n hC H 0 2 z (by norm_num) (by norm_num) (by dsimp [R];norm_num;linarith [abs_nonneg b]) hz1 hz2
  have H2 := term_bound R C n hC H (1/2) (-1) z (by norm_num) (by norm_num) (by dsimp [R];norm_num;linarith [abs_nonneg b]) hz1 hz2
  have H3 := term_bound R C n hC H b (-1) z (by norm_num) (by norm_num) (by dsimp [R];simp;linarith) hz1 hz2
  unfold quotient
  rw [norm_mul,norm_mul,norm_pow]
  have H2' := pow_le_pow_left₀ (norm_nonneg _) H2 2
  have H4 := mul_le_mul H1 H2' (sq_nonneg _) (by positivity)
  have H5 := mul_le_mul H4 H3 (norm_nonneg _) (by positivity)
  refine H5.trans_eq ?_
  calc
    _ = (K*(1+|z.re|)^n)^4 := by dsimp [K];ring
    _ = _ := by rw [mul_pow,← pow_mul,mul_comm n 4]

theorem term_unit (c k x : ℝ) (h : (k*x)≠0) : ‖term c k (x:ℂ)‖=1 := by
  rw [term_norm_eq]
  simp only [ofReal_re,ofReal_im,mul_zero,sub_zero,add_zero]
  rw [div_self (Gamma_ne_zero_im _ (by simpa [vertical_im] using h)),norm_one]

theorem quotient_unit (b x : ℝ) (hx : x≠0) : ‖quotient b (x:ℂ)‖=1 := by
  unfold quotient
  rw [norm_mul,norm_mul,norm_pow,term_unit 0 2 x (by positivity),
    term_unit (1/2) (-1) x (by simpa using hx),term_unit b (-1) x (by simpa using hx)]
  norm_num

#print axioms term_norm_eq
#print axioms quotient_polynomial
#print axioms quotient_unit
end HilbertReflectedGammaBound
